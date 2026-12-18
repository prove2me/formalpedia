-- Prove2me | solution 1 for ReputationExit.payoff_bound_low_survival
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:54:37.055656+00:00
-- url     : https://prove2.me/submissions/3cb06627-e0ae-4e7e-8ca0-2d9919877871

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

set_option autoImplicit false

-- ===== part T2F =====


namespace ReputationExit.T2F

open MeasureTheory Set Filter Topology

noncomputable section

variable {R Y : Type*} [Fintype Y] (E : Env R Y)

lemma tsum_pmf_bound (γ : PMF E.C) (g : E.C → ℝ) {K : ℝ} (hg : ∀ c, |g c| ≤ K) :
    Summable (fun c => (γ c).toReal * g c) ∧ |∑' c, (γ c).toReal * g c| ≤ K := by
  have hγ : Summable (fun c => (γ c).toReal) := ENNReal.summable_toReal (PMF.tsum_coe γ ▸ ENNReal.one_ne_top)
  have hγ1 : ∑' c, (γ c).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun c => PMF.apply_ne_top γ c), PMF.tsum_coe]; simp
  have hs : Summable (fun c => (γ c).toReal * g c) := by
    refine Summable.of_norm_bounded (g := fun c => (γ c).toReal * K) (hγ.mul_right K) (fun c => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hg c) ENNReal.toReal_nonneg
  refine ⟨hs, ?_⟩
  rw [abs_le]
  constructor
  · have h1 : ∀ c, (γ c).toReal * (-K) ≤ (γ c).toReal * g c := fun c =>
      mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hg c)) ENNReal.toReal_nonneg
    have : ∑' c, (γ c).toReal * (-K) ≤ ∑' c, (γ c).toReal * g c :=
      (hγ.mul_right (-K)).tsum_le_tsum h1 hs
    rw [tsum_mul_right, hγ1] at this; linarith
  · have : ∑' c, (γ c).toReal * g c ≤ ∑' c, (γ c).toReal * K :=
      hs.tsum_le_tsum (fun c => mul_le_mul_of_nonneg_left (le_of_abs_le (hg c))
        ENNReal.toReal_nonneg) (hγ.mul_right _)
    rw [tsum_mul_right, hγ1] at this; linarith

lemma depth_bound {δ s B : ℝ} (S : Set R) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hsurv : ∀ r ∈ S, ∀ c y, 0 ≤ E.survSig r c y) (hsum : ∀ r ∈ S, ∀ c, ∑ y, E.survSig r c y ≤ s)
    (hpay : ∀ r ∈ S, ∀ c, |E.pay r c| ≤ s * B) (τ : E.History → PMF E.C) (σS : E.History → R)
    (hσ : ∀ h, σS h ∈ S) :
    ∀ t h, |E.depthValue δ τ σS t h| ≤ s ^ t * (s * B) := by
  intro t
  induction t with
  | zero =>
    intro h
    simp only [Env.depthValue, Env.stageValue, pow_zero, one_mul]
    exact (tsum_pmf_bound E (τ h) _ (fun c => hpay (σS h) (hσ h) c)).2
  | succ t ih =>
    intro h
    simp only [Env.depthValue]
    have hin : ∀ c : E.C, |∑ y, E.survSig (σS h) c y *
        E.depthValue δ τ σS t (h ++ [(y, c)])| ≤ s ^ (t + 1) * (s * B) := by
      intro c
      calc |∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS t (h ++ [(y, c)])|
          ≤ ∑ y, |E.survSig (σS h) c y * E.depthValue δ τ σS t (h ++ [(y, c)])| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y, E.survSig (σS h) c y * (s ^ t * (s * B)) := by
            refine Finset.sum_le_sum (fun y _ => ?_)
            rw [abs_mul, abs_of_nonneg (hsurv _ (hσ h) _ _)]
            exact mul_le_mul_of_nonneg_left (ih _) (hsurv _ (hσ h) _ _)
        _ = (∑ y, E.survSig (σS h) c y) * (s ^ t * (s * B)) := by rw [Finset.sum_mul]
        _ ≤ s * (s ^ t * (s * B)) := by
            refine mul_le_mul_of_nonneg_right (hsum _ (hσ h) _) ?_
            exact le_trans (abs_nonneg _) (ih [])
        _ = s ^ (t + 1) * (s * B) := by ring
    have hrw : (fun c : E.C => ∑ y, ((τ h c).toReal * E.survSig (σS h) c y *
        E.depthValue δ τ σS t (h ++ [(y, c)]))) = fun c => (τ h c).toReal *
        ∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS t (h ++ [(y, c)]) := by
      funext c; rw [Finset.mul_sum]; congr 1; funext y; ring
    rw [hrw, abs_mul, abs_of_nonneg hδ0]
    have := (tsum_pmf_bound E (τ h) _ hin).2
    calc δ * |∑' c, (τ h c).toReal *
          ∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS t (h ++ [(y, c)])|
        ≤ 1 * (s ^ (t + 1) * (s * B)) :=
          mul_le_mul hδ1 this (abs_nonneg _) zero_le_one
      _ = s ^ (t + 1) * (s * B) := one_mul _

end

end ReputationExit.T2F

namespace ReputationExit

open Set

theorem payoff_bound_low_survival_main {R Y : Type*} [Fintype Y] (E : Env R Y) {δ s B : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hs0 : 0 ≤ s) (hs1 : s < 1) (hB : 0 ≤ B)
    (hsurv : ∀ γ, ∀ r ∈ E.resp γ, ∀ c y, 0 ≤ E.survSig r c y)
    (hsum : ∀ γ, ∀ r ∈ E.resp γ, ∀ c, ∑ y, E.survSig r c y ≤ s)
    (hpay : ∀ γ, ∀ r ∈ E.resp γ, ∀ c, |E.pay r c| ≤ s * B) :
    (∀ (τ : E.History → PMF E.C) (σS : E.History → R), (∀ h, ∃ γ, σS h ∈ E.resp γ) →
        ∀ h : E.History, |E.contValue δ τ σS h| ≤ s * B / (1 - s)) ∧
    ∀ (cstar : E.C) (p : ℝ),
      E.upperSeq cstar δ p ≤ s * B / (1 - s) ∧ E.lowerSeq cstar δ p ≤ s * B / (1 - s) ∧
      E.upperMarkov cstar δ p ≤ s * B / (1 - s) ∧ E.lowerMarkov cstar δ p ≤ s * B / (1 - s) := by
  have hbd0 : 0 ≤ s * B / (1 - s) := div_nonneg (mul_nonneg hs0 hB) (by linarith)
  have hgeo : HasSum (fun t : ℕ => s ^ t * (s * B)) (s * B / (1 - s)) := by
    have := (hasSum_geometric_of_lt_one hs0 hs1).mul_right (s * B)
    have e : s * B / (1 - s) = (1 - s)⁻¹ * (s * B) := by rw [div_eq_mul_inv, mul_comm]
    rw [e]; exact this
  set S : Set R := {r | ∃ γ, r ∈ E.resp γ}
  have key : ∀ (τ : E.History → PMF E.C) (σS : E.History → R), (∀ h, ∃ γ, σS h ∈ E.resp γ) →
      ∀ h : E.History, |E.contValue δ τ σS h| ≤ s * B / (1 - s) := by
    intro τ σS hσ h
    have hb := T2F.depth_bound E S hδ0 hδ1 (fun r ⟨γ, hr⟩ => hsurv γ r hr)
      (fun r ⟨γ, hr⟩ => hsum γ r hr) (fun r ⟨γ, hr⟩ => hpay γ r hr) τ σS hσ
    unfold Env.contValue
    have hsm : Summable (fun t => E.depthValue δ τ σS t h) :=
      Summable.of_norm_bounded hgeo.summable (fun t => by rw [Real.norm_eq_abs]; exact hb t h)
    rw [abs_le]
    constructor
    · have := hgeo.summable.neg.tsum_le_tsum (f := fun t => -(s ^ t * (s * B)))
        (fun t => neg_le_of_abs_le (hb t h)) hsm
      rw [tsum_neg, hgeo.tsum_eq] at this; linarith
    · have := hsm.tsum_le_tsum (fun t => le_of_abs_le (hb t h)) hgeo.summable
      rwa [hgeo.tsum_eq] at this
  refine ⟨key, fun cstar p => ?_⟩
  have hmem : ∀ x ∈ E.seqPayoffs cstar δ p, |x| ≤ s * B / (1 - s) := by
    rintro x ⟨σ, μ, hσ, rfl⟩; exact key _ _ (fun h => ⟨_, hσ.2.2.1 h⟩) _
  have hmemM : ∀ x ∈ E.markovPayoffs cstar δ p, |x| ≤ s * B / (1 - s) := by
    rintro x ⟨σ, μ, hσ, rfl⟩; exact key _ _ (fun h => ⟨_, hσ.1.2.2.1 h⟩) _
  have hsup : ∀ S : Set ℝ, (∀ x ∈ S, |x| ≤ s * B / (1 - s)) → sSup S ≤ s * B / (1 - s) :=
    fun S hS => Real.sSup_le (fun x hx => le_of_abs_le (hS x hx)) hbd0
  have hinf : ∀ S : Set ℝ, (∀ x ∈ S, |x| ≤ s * B / (1 - s)) → sInf S ≤ s * B / (1 - s) := by
    intro S hS
    rcases S.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · rw [he, Real.sInf_empty]; exact hbd0
    · exact (csInf_le ⟨-(s * B / (1 - s)), fun y hy => neg_le_of_abs_le (hS y hy)⟩ hx).trans
        (le_of_abs_le (hS x hx))
  exact ⟨hsup _ hmem, hinf _ hmem, hsup _ hmemM, hinf _ hmemM⟩

end ReputationExit

open ReputationExit Set in
theorem solution {R Y : Type*} [Fintype Y] (E : Env R Y) {δ s B : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hs0 : 0 ≤ s) (hs1 : s < 1) (hB : 0 ≤ B)
    (hsurv : ∀ γ, ∀ r ∈ E.resp γ, ∀ c y, 0 ≤ E.survSig r c y)
    (hsum : ∀ γ, ∀ r ∈ E.resp γ, ∀ c, ∑ y, E.survSig r c y ≤ s)
    (hpay : ∀ γ, ∀ r ∈ E.resp γ, ∀ c, |E.pay r c| ≤ s * B) :
    (∀ (τ : E.History → PMF E.C) (σS : E.History → R), (∀ h, ∃ γ, σS h ∈ E.resp γ) →
        ∀ h : E.History, |E.contValue δ τ σS h| ≤ s * B / (1 - s)) ∧
    ∀ (cstar : E.C) (p : ℝ),
      E.upperSeq cstar δ p ≤ s * B / (1 - s) ∧ E.lowerSeq cstar δ p ≤ s * B / (1 - s) ∧
      E.upperMarkov cstar δ p ≤ s * B / (1 - s) ∧ E.lowerMarkov cstar δ p ≤ s * B / (1 - s) :=
  ReputationExit.payoff_bound_low_survival_main E hδ0 hδ1 hs0 hs1 hB hsurv hsum hpay
