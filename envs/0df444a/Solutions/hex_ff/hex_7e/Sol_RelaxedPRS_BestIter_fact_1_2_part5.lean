-- Prove2me | solution 1 for RelaxedPRS.BestIter.fact_1_2_part5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:50:11.145337+00:00
-- url     : https://prove2.me/submissions/b10c6374-1798-4639-97bd-91e77550f64f

import Mathlib
import Definitions.hex_e9.hex_0f.Def_ThreeOpSplitting_ConvexRates_Problem
import Definitions.hex_96.hex_c2.Def_MoreauProx_Characterization_GammaZero
import Definitions.hex_0e.hex_1c.Def_RelaxedPRS_BestIter_Setting
open ThreeOpSplitting.ConvexRates MoreauProx.Characterization Filter

namespace RelaxedPRS.FactPart5Aux

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma prox_finite {γ : ℝ} {f : H → EReal} (hf : IsProperClosedConvex f) {P : H → H}
    (hP : IsProx γ f P) (x : H) : f (P x) = (((f (P x)).toReal : ℝ) : EReal) := by
  obtain ⟨hbot, ⟨x0, hx0⟩, -, -⟩ := hf
  have h := hP x x0
  have htop : f (P x) ≠ ⊤ := by
    intro h'
    rw [h', EReal.top_add_coe] at h
    have : f x0 + ((‖x0 - x‖ ^ 2 / (2 * γ) : ℝ) : EReal) ≠ ⊤ := by
      lift f x0 to ℝ using ⟨hx0, hbot x0⟩ with r
      rw [← EReal.coe_add]; exact EReal.coe_ne_top _
    exact this (top_le_iff.mp h)
  exact (EReal.coe_toReal htop (hbot _)).symm

/-- Variational inequality of the prox: `⟪x - P x, u - P x⟫ ≤ γ (f u - f (P x))` at `u = P y`. -/
lemma prox_vi {γ : ℝ} (hγ : 0 < γ) {f : H → EReal} (hf : IsProperClosedConvex f) {P : H → H}
    (hP : IsProx γ f P) (x y : H) :
    inner ℝ (x - P x) (P y - P x) ≤ γ * ((f (P y)).toReal - (f (P x)).toReal) := by
  set p := P x
  set q := P y
  set a := (f p).toReal
  set b := (f q).toReal
  have hpa : f p = (a : EReal) := prox_finite hf hP x
  have hqb : f q = (b : EReal) := prox_finite hf hP y
  have hconv := hf.2.2.2
  -- for every t ∈ (0,1]: real inequality
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 →
      a + ‖p - x‖ ^ 2 / (2 * γ) ≤ (1 - t) * a + t * b + ‖(p + t • (q - p)) - x‖ ^ 2 / (2 * γ) := by
    intro t ht0 ht1
    have hmem : ((1 - t) • (p, a) + t • (q, b) : H × ℝ) ∈ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} :=
      hconv (by simp [hpa]) (by simp [hqb]) (by linarith) ht0.le (by ring)
    have hw : (1 - t) • p + t • q = p + t • (q - p) := by
      simp only [smul_sub, sub_smul, one_smul]; abel
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, hw] at hmem
    have h := hP x (p + t • (q - p))
    rw [hpa] at h
    have h2 := h.trans (add_le_add hmem le_rfl)
    rw [← EReal.coe_add, ← EReal.coe_add] at h2
    exact_mod_cast h2
  -- expand the squared norm
  have expand : ∀ t : ℝ, ‖(p + t • (q - p)) - x‖ ^ 2 =
      ‖p - x‖ ^ 2 + 2 * t * inner ℝ (p - x) (q - p) + t ^ 2 * ‖q - p‖ ^ 2 := by
    intro t
    have : (p + t • (q - p)) - x = (p - x) + t • (q - p) := by abel
    rw [this, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  -- divide by t: γ-scaled inequality with an O(t) error
  have key2 : ∀ t : ℝ, 0 < t → t ≤ 1 →
      inner ℝ (x - p) (q - p) ≤ γ * (b - a) + t * (‖q - p‖ ^ 2 / 2) := by
    intro t ht0 ht1
    have h := key t ht0 ht1
    rw [expand t] at h
    have hinner : inner ℝ (x - p) (q - p) = - inner ℝ (p - x) (q - p) := by
      rw [← inner_neg_left, neg_sub]
    rw [hinner]
    have h2γ : 0 < 2 * γ := by linarith
    have h3 : t * (2 * γ) * a ≤ t * (2 * γ) * b + 2 * t * inner ℝ (p - x) (q - p) +
        t ^ 2 * ‖q - p‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left h h2γ.le
      field_simp at this
      nlinarith [this]
    have h4 : (2 * γ) * a ≤ (2 * γ) * b + 2 * inner ℝ (p - x) (q - p) + t * ‖q - p‖ ^ 2 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_lt_mul_of_pos_left hc ht0]
    nlinarith [h4]
  -- let t → 0
  apply le_of_forall_pos_lt_add
  intro ε hε
  set C := ‖q - p‖ ^ 2 / 2 + 1
  have hC : 0 < C := by positivity
  set t := min 1 (ε / (2 * C))
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htC : t * C ≤ ε / 2 := by
    calc t * C ≤ ε / (2 * C) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC.le
      _ = ε / 2 := by field_simp
  have h := key2 t ht0 ht1
  have : t * (‖q - p‖ ^ 2 / 2) ≤ t * C := mul_le_mul_of_nonneg_left (by show _ ≤ ‖q - p‖ ^ 2 / 2 + 1; linarith) ht0.le
  linarith

lemma prox_firm {γ : ℝ} (hγ : 0 < γ) {f : H → EReal} (hf : IsProperClosedConvex f) {P : H → H}
    (hP : IsProx γ f P) (x y : H) :
    ‖P x - P y‖ ^ 2 ≤ inner ℝ (x - y) (P x - P y) := by
  have h1 := prox_vi hγ hf hP x y
  have h2 := prox_vi hγ hf hP y x
  have e : inner ℝ (x - y) (P x - P y) - ‖P x - P y‖ ^ 2 =
      - inner ℝ (x - P x) (P y - P x) - inner ℝ (y - P y) (P x - P y) := by
    rw [← real_inner_self_eq_norm_sq]
    have : P y - P x = -(P x - P y) := by abel
    rw [this, inner_neg_right]
    have : x - y = (x - P x) - (y - P y) + (P x - P y) := by abel
    rw [this, inner_add_left, inner_sub_left]
    ring
  nlinarith

lemma refl_nonexp {γ : ℝ} (hγ : 0 < γ) {f : H → EReal} (hf : IsProperClosedConvex f) {P : H → H}
    (hP : IsProx γ f P) (x y : H) :
    ‖RelaxedPRS.StrongCvx.refl P x - RelaxedPRS.StrongCvx.refl P y‖ ≤ ‖x - y‖ := by
  have hfirm := prox_firm hγ hf hP x y
  have e : RelaxedPRS.StrongCvx.refl P x - RelaxedPRS.StrongCvx.refl P y =
      (2 : ℝ) • (P x - P y) - (x - y) := by
    simp only [RelaxedPRS.StrongCvx.refl, smul_sub]; abel
  rw [e]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  · rw [norm_sub_sq_real, norm_smul, inner_smul_left, mul_pow, Real.norm_eq_abs]
    simp only [RCLike.conj_to_real]
    rw [real_inner_comm]
    norm_num
    nlinarith

lemma km_identity (l : ℝ) (u v : H) : ‖(1 - l) • u + l • v‖ ^ 2 =
    (1 - l) * ‖u‖ ^ 2 + l * ‖v‖ ^ 2 - l * (1 - l) * ‖v - u‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    real_inner_comm u v]
  ring

end RelaxedPRS.FactPart5Aux

open RelaxedPRS.FactPart5Aux in
theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f g : H → EReal) (hf : IsProperClosedConvex f) (hg : IsProperClosedConvex g)
    (γ : ℝ) (hγ : 0 < γ) (Pf Pg : H → H) (hPf : IsProx γ f Pf) (hPg : IsProx γ g Pg)
    (lam : ℕ → ℝ) (hlam : ∀ k, 0 < lam k ∧ lam k ≤ 1)
    (z : ℕ → H) (hz : RelaxedPRS.StrongCvx.IsPRSRun Pf Pg lam z) (zs : H) (hzs : RelaxedPRS.StrongCvx.TPRS Pf Pg zs = zs) :
    Summable (fun i => lam i * (1 - lam i) * ‖RelaxedPRS.StrongCvx.TPRS Pf Pg (z i) - z i‖ ^ 2) ∧
    ∑' i, lam i * (1 - lam i) * ‖RelaxedPRS.StrongCvx.TPRS Pf Pg (z i) - z i‖ ^ 2 ≤ ‖z 0 - zs‖ ^ 2 := by
  set T := RelaxedPRS.StrongCvx.TPRS Pf Pg
  have hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖ := fun x y =>
    (refl_nonexp hγ hf hPf _ _).trans (refl_nonexp hγ hg hPg x y)
  set a : ℕ → ℝ := fun i => lam i * (1 - lam i) * ‖T (z i) - z i‖ ^ 2
  have ha : ∀ i, 0 ≤ a i := fun i => by
    have := hlam i
    exact mul_nonneg (mul_nonneg this.1.le (by linarith)) (sq_nonneg _)
  have step : ∀ k, ‖z (k + 1) - zs‖ ^ 2 ≤ ‖z k - zs‖ ^ 2 - a k := by
    intro k
    set l := lam k
    set u := z k - zs
    set v := T (z k) - zs
    have hv : ‖v‖ ≤ ‖u‖ := by
      have := hT (z k) zs
      rw [hzs] at this; exact this
    have e1 : z (k + 1) - zs = (1 - l) • u + l • v := by
      rw [hz k]; simp only [u, v, smul_sub, sub_smul, one_smul]; abel
    have e2 : T (z k) - z k = v - u := by simp only [u, v]; abel
    show _ ≤ _ - l * (1 - l) * ‖T (z k) - z k‖ ^ 2
    rw [e1, e2]
    have hid : ‖(1 - l) • u + l • v‖ ^ 2 =
        (1 - l) * ‖u‖ ^ 2 + l * ‖v‖ ^ 2 - l * (1 - l) * ‖v - u‖ ^ 2 := by
      exact km_identity l u v
    rw [hid]
    have hl := hlam k
    have : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
    nlinarith
  have tele : ∀ n, ∑ i ∈ Finset.range n, a i ≤ ‖z 0 - zs‖ ^ 2 - ‖z n - zs‖ ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [step n]
  have bound : ∀ n, ∑ i ∈ Finset.range n, a i ≤ ‖z 0 - zs‖ ^ 2 := fun n => by
    linarith [tele n, sq_nonneg ‖z n - zs‖]
  have hs : Summable a := summable_of_sum_range_le ha bound
  exact ⟨hs, hs.tsum_le_of_sum_range_le bound⟩
