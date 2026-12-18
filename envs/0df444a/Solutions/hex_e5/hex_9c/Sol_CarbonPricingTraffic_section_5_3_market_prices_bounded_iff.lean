-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_3_market_prices_bounded_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:23:21.942679+00:00
-- url     : https://prove2.me/submissions/ca890ddb-c04b-4f7d-9bdf-f33de2ce4197

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_29.hex_ed.Thm_CarbonPricingTraffic_lemma_3_1
import Theorems.hex_b2.hex_0a.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_feasible
import Theorems.hex_44.hex_6b.Thm_CarbonPricingTraffic_section_5_3_market_prices_compact

namespace CarbonPricingTraffic.Aux

open Inst

lemma feasible_closed (N : Inst) : IsClosed N.feasible := by
  have h1 : IsClosed {x : N.Flow | ∀ ip, 0 ≤ x ip} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ip => isClosed_le continuous_const (continuous_apply ip)
  have h2 : IsClosed {x : N.Flow | ∀ i, ∑ p : N.P i, x ⟨i, p⟩ = N.d i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      (continuous_finsetSum _ fun p _ => continuous_apply _) continuous_const
  exact h1.inter h2

lemma feasible_le (N : Inst) {x : N.Flow} (hx : x ∈ N.feasible) (ip : N.Path) :
    x ip ≤ N.d ip.1 := by
  obtain ⟨i, p⟩ := ip
  rw [← hx.2 i]
  exact Finset.single_le_sum (f := fun q : N.P i => x ⟨i, q⟩) (fun q _ => hx.1 ⟨i, q⟩)
    (Finset.mem_univ p)

lemma feasible_compact (N : Inst) : IsCompact N.feasible := by
  refine (isCompact_Icc (a := (0 : N.Flow)) (b := fun ip => N.d ip.1)).of_isClosed_subset
    (feasible_closed N) fun x hx => ⟨fun ip => hx.1 ip, fun ip => feasible_le N hx ip⟩

lemma feasible_nonempty (N : Inst) : N.feasible.Nonempty := by
  classical
  let p0 : ∀ i, N.P i := fun i => Classical.arbitrary _
  refine ⟨fun ip => if ip.2 = p0 ip.1 then N.d ip.1 else 0, fun ip => ?_, fun i => ?_⟩
  · dsimp only; split_ifs
    · exact (N.d_pos _).le
    · exact le_refl _
  · simp

lemma feasible_convex (N : Inst) : Convex ℝ N.feasible := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun ip => ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 ip)) (mul_nonneg hb (hy.1 ip))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2 i, hy.2 i]
    rw [← add_mul, hab, one_mul]

/-- linear functionals are continuous -/
lemma continuous_lin {N : Inst} (c : N.Flow) : Continuous fun x : N.Flow => ∑ ip, c ip * x ip :=
  continuous_finsetSum _ fun ip _ => continuous_const.mul (continuous_apply ip)

/-- a pairing of converging sequences converges -/
lemma tendsto_pair {κ : Type} [Fintype κ] {c x : ℕ → κ → ℝ} {c₀ x₀ : κ → ℝ}
    (hc : Filter.Tendsto c Filter.atTop (nhds c₀)) (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => ∑ ip, c n ip * x n ip) Filter.atTop (nhds (∑ ip, c₀ ip * x₀ ip)) :=
  tendsto_finsetSum _ fun ip _ =>
    ((continuous_apply ip).tendsto _ |>.comp hc).mul ((continuous_apply ip).tendsto _ |>.comp hx)

/-- composition with a function continuous on `F` -/
lemma tendsto_on {N : Inst} {f : N.Flow → N.Flow} (hf : ContinuousOn f N.feasible)
    {x : ℕ → N.Flow} {x₀ : N.Flow} (hxF : ∀ n, x n ∈ N.feasible) (hx₀ : x₀ ∈ N.feasible)
    (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x₀)) :=
  (hf x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hx, Filter.Eventually.of_forall hxF⟩)

end CarbonPricingTraffic.Aux

open CarbonPricingTraffic CarbonPricingTraffic.Inst CarbonPricingTraffic.Aux in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (g0 : J → N.Path → ℝ) (B : J → ℝ)
    (hB : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g0) B y) :
    Bornology.IsBounded {price : J → ℝ | (∀ j, 0 ≤ price j) ∧
        ∃ x ∈ N.WE τ (Inst.constExt g0) price, N.Respects (Inst.constExt g0) B x ∧
          ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0} ↔
      ∃ y ∈ N.feasible, N.StrictlyRespects (Inst.constExt g0) B y := by
  classical
  set G : J → N.Flow → ℝ := fun j w => Inst.totalExt (Inst.constExt g0) j w with hGdef
  have hGlin : ∀ j (y z : N.Flow) (s t : ℝ), G j (s • y + t • z) = s * G j y + t * G j z := by
    intro j y z s t
    simp only [hGdef, Inst.totalExt, Inst.constExt, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hGsub : ∀ j (y z : N.Flow), G j (fun ip => y ip - z ip) = G j y - G j z := by
    intro j y z
    simp only [hGdef, Inst.totalExt, Inst.constExt, mul_sub, Finset.sum_sub_distrib]
  have hsplit : ∀ (p : J → ℝ) (x w : N.Flow),
      ∑ ip, pricedCost τ (Inst.constExt g0) p x ip * w ip =
        ∑ ip, τ x ip * w ip + ∑ j, p j * G j w := by
    intro p x w
    simp only [pricedCost, Inst.constExt, hGdef, Inst.totalExt, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ip _ => by ring
  constructor
  · intro hbdd
    by_contra hS
    set C : Set (J → ℝ) := (fun y => fun j => G j y - B j) '' N.feasible with hCdef
    set O : Set (J → ℝ) := {v | ∀ j, v j < 0} with hOdef
    have hOc : Convex ℝ O := by
      intro a ha b hb s t hs ht hst j
      change s * a j + t * b j < 0
      rcases hs.eq_or_lt with h | h
      · subst h; simp at hst; subst hst; simpa using hb j
      · nlinarith [ha j, hb j]
    have hOo : IsOpen O := by
      simp only [hOdef, Set.setOf_forall]
      exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply j) continuous_const
    have hCc : Convex ℝ C := by
      rintro _ ⟨y1, hy1, rfl⟩ _ ⟨y2, hy2, rfl⟩ s t hs ht hst
      refine ⟨s • y1 + t • y2, feasible_convex N hy1 hy2 hs ht hst, ?_⟩
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hGlin]
      have : B j = s * B j + t * B j := by rw [← add_mul, hst, one_mul]
      linarith
    have hdisj : Disjoint O C := by
      refine Set.disjoint_left.2 fun v hvO hvC => ?_
      obtain ⟨y, hy, rfl⟩ := hvC
      exact hS ⟨y, hy, fun j => by have := hvO j; simp only at this; change G j y < B j; linarith⟩
    obtain ⟨f, u, hfO, hfC⟩ := geometric_hahn_banach_open hOc hOo hCc hdisj
    set μ : J → ℝ := fun j => f (Pi.single j 1) with hμdef
    have hf : ∀ v : J → ℝ, f v = ∑ j, v j * μ j := by
      intro v
      have hv : v = ∑ j, v j • (Pi.single j (1 : ℝ) : J → ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, hμdef]
    obtain ⟨y0, hy0, hy0B⟩ := hB
    have hfy : ∀ y ∈ N.feasible, u ≤ ∑ j, (G j y - B j) * μ j := fun y hy => by
      rw [← hf]; exact hfC _ ⟨y, hy, rfl⟩
    have hμ0 : ∀ j, 0 ≤ μ j := by
      intro j
      by_contra hneg
      push Not at hneg
      set T := (|u| + |∑ k, μ k| + 1) / (-μ j) with hT
      have hTpos : 0 < T := div_pos (by positivity) (neg_pos.2 hneg)
      set a : J → ℝ := fun k => -1 - (if k = j then T else 0) with ha
      have haO : a ∈ O := fun k => by
        simp only [ha]; split_ifs <;> linarith
      have h1 := hfO a haO
      rw [hf] at h1
      have h2 : ∑ k, a k * μ k = -∑ k, μ k - T * μ j := by
        simp only [ha, sub_mul, neg_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
          ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have h3 : T * μ j = -(|u| + |∑ k, μ k| + 1) := by
        rw [hT, div_mul_eq_mul_div, div_eq_iff (neg_pos.2 hneg).ne']; ring
      rw [h2, h3] at h1
      have h4 := le_abs_self u
      have h5 := le_abs_self (∑ k, μ k)
      linarith
    have hu0 : 0 ≤ u := by
      by_contra hneg
      push Not at hneg
      have hsum0 : 0 ≤ ∑ k, μ k := Finset.sum_nonneg fun k _ => hμ0 k
      set ε := -u / (∑ k, μ k + 1) with hε
      have hεpos : 0 < ε := div_pos (neg_pos.2 hneg) (by linarith)
      have haO : (fun _ => -ε) ∈ O := fun k => by simp only; linarith
      have h1 := hfO _ haO
      rw [hf] at h1
      simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum] at h1
      have h2 : ε * (∑ k, μ k + 1) = -u := by rw [hε]; field_simp
      nlinarith
    have hpos : ∃ j0, 0 < μ j0 := by
      by_contra hno
      push Not at hno
      have hz : ∀ j, μ j = 0 := fun j => le_antisymm (hno j) (hμ0 j)
      have h1 := hfO (fun _ => -1) (fun k => by simp)
      have h2 := hfy y0 hy0
      simp only [hf, hz, mul_zero, Finset.sum_const_zero] at h1 h2
      linarith
    obtain ⟨j0, hj0⟩ := hpos
    obtain ⟨l, hl, x, hxW, hxB, hxs⟩ :=
      section_5_3_market_equilibrium_feasible N τ hτ g0 B ⟨y0, hy0, hy0B⟩
    have hxF : x ∈ N.feasible := hxW.1
    have hμx : ∀ j, μ j * (G j x - B j) = 0 := by
      have h := hfy x hxF
      have hnp : ∀ j ∈ Finset.univ, (G j x - B j) * μ j ≤ 0 := fun j _ =>
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hxB j)) (hμ0 j)
      have hsum : ∑ j, (G j x - B j) * μ j = 0 :=
        le_antisymm (Finset.sum_nonpos hnp) (hu0.trans h)
      intro j
      rw [mul_comm]
      exact (Finset.sum_eq_zero_iff_of_nonpos hnp).1 hsum j (Finset.mem_univ j)
    have hmem : ∀ t : ℝ, 0 ≤ t → (fun j => l j + t * μ j) ∈ {price : J → ℝ | (∀ j, 0 ≤ price j) ∧
        ∃ x ∈ N.WE τ (Inst.constExt g0) price, N.Respects (Inst.constExt g0) B x ∧
          ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0} := by
      intro t ht
      refine ⟨fun j => add_nonneg (hl j) (mul_nonneg ht (hμ0 j)), x, ?_, hxB, fun j => ?_⟩
      · refine (lemma_3_1 N _ x hxF).2 fun y hy => ?_
        have hvi := (lemma_3_1 N _ x hxF).1 hxW y hy
        have e1 := hsplit l x (fun ip => y ip - x ip)
        have e2 := hsplit (fun j => l j + t * μ j) x (fun ip => y ip - x ip)
        rw [e1] at hvi
        rw [e2]
        have hμy : 0 ≤ ∑ j, μ j * G j (fun ip => y ip - x ip) := by
          have h := hfy y hy
          have : ∑ j, (G j y - B j) * μ j ≤ ∑ j, μ j * G j (fun ip => y ip - x ip) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [hGsub]
            have := hxB j
            change G j x ≤ B j at this
            nlinarith [hμ0 j]
          linarith
        have e3 : ∑ j, (l j + t * μ j) * G j (fun ip => y ip - x ip) =
            ∑ j, l j * G j (fun ip => y ip - x ip) + t * ∑ j, μ j * G j (fun ip => y ip - x ip) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [e3]
        nlinarith
      · change (l j + t * μ j) * (G j x - B j) = 0
        have h1 := hxs j
        change l j * (G j x - B j) = 0 at h1
        have h2 := hμx j
        linear_combination h1 + t * h2
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hbdd
    set t := (R + |l j0| + 1) / μ j0 with ht
    have ht0 : 0 ≤ t := by
      rw [ht]
      have h0 := hR _ (hmem 0 le_rfl)
      have : 0 ≤ R := (norm_nonneg _).trans h0
      positivity
    have h1 := hR _ (hmem t ht0)
    have h2 := norm_le_pi_norm (fun j => l j + t * μ j) j0
    have h3 : t * μ j0 = R + |l j0| + 1 := by rw [ht]; field_simp
    simp only [Real.norm_eq_abs] at h2
    have h4 : l j0 + t * μ j0 ≤ |l j0 + t * μ j0| := le_abs_self _
    nlinarith [neg_abs_le (l j0)]
  · intro hS
    exact (section_5_3_market_prices_compact N τ hτ g0 B hS).2.isBounded
