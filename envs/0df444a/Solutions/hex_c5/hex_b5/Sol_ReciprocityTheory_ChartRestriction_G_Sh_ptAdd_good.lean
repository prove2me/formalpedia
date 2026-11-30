-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Sh.ptAdd_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:57:34.824123+00:00
-- url     : https://prove2.me/submissions/545fb1be-c45e-4f0f-8780-db0f97bf7bff

import Mathlib
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_f9.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtSolveMapFixedIff
import Definitions.hex_ca.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtRescaleGood
import Theorems.hex_63.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_Sh_ptc_elim_const
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.ChartRestriction.G.Sh
open MvPowerSeries ReciprocityTheory.PGsh
open Classical
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
private theorem hs_lemma {σ τ : Type*} [Finite σ] {a : σ → MvPowerSeries τ C}
    (ha : ∀ s, constantCoeff (a s) = 0) : HasSubst a :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero ha
private theorem pc_lemma_9 {σ τ : Type*} {a : σ → MvPowerSeries τ C}
    (ha : ∀ s, constantCoeff (a s) = 0) {m : σ →₀ ℕ} (hm : m ≠ 0) :
    constantCoeff (m.prod fun s n => a s ^ n) = 0 := by
  obtain ⟨s, hs⟩ : ∃ s, m s ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hm (Finsupp.ext hc)
  unfold Finsupp.prod
  rw [map_prod]
  exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hs) (by simp [ha s, hs])
private theorem cc_lemma_2 {σ τ : Type*} [Finite σ] {a : σ → MvPowerSeries τ C}
    (ha : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ C) (hf : constantCoeff f = 0) :
    constantCoeff (subst a f) = 0 := by
  rw [constantCoeff_subst (hs_lemma ha)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro m
  by_cases hm : m = 0
  · rw [hm]
    simp [hf, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  · rw [pc_lemma_9 ha hm, smul_zero]
private theorem fs_lemma_4 {α : Type*} (g : α → C) (hg : ∀ i, g i ∈ ptIntSub v) :
    ∑ᶠ i, g i ∈ ptIntSub v := by
  by_cases hfin : (Function.support g).Finite
  · rw [finsum_eq_sum g hfin]
    exact Subring.sum_mem _ fun i _ => hg i
  · rw [finsum_of_infinite_support hfin]
    exact Subring.zero_mem _
private theorem int_lemma_3 {σ τ : Type*} [Finite σ] {a : σ → MvPowerSeries τ C}
    (ha : ∀ s, constantCoeff (a s) = 0) (hai : ∀ s, a s ∈ ptIntSer v τ)
    (f : MvPowerSeries σ C) (hf : MvIsInt v f) : subst a f ∈ ptIntSer v τ := by
  show ∀ e, coeff e (subst a f) ∈ ptIntSub v
  intro e
  rw [coeff_subst (hs_lemma ha)]
  apply fs_lemma_4
  intro m
  have hp : (m.prod fun s n => a s ^ n) ∈ ptIntSer v τ := by
    unfold Finsupp.prod
    exact Subring.prod_mem _ fun s _ => Subring.pow_mem _ (hai s) _
  have hp' : ∀ α, coeff α (m.prod fun s n => a s ^ n) ∈ ptIntSub v := hp
  have hfm : coeff m f ∈ ptIntSub v := hf m
  rw [smul_eq_mul]
  exact Subring.mul_mem _ hfm (hp' e)
end
end ReciprocityTheory.ChartRestriction.G.Sh
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Sh
open MvPowerSeries ReciprocityTheory.PGsh
open Classical
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.Sh
theorem _root_.solution (G : LogFGL v d) {τ : Type*} {x y : Fin d → MvPowerSeries τ C}
    (hx : PTGood v x) (hy : PTGood v y) : PTGood v (ptAdd G x y) := by
  have hx0 : ∀ a, constantCoeff (x a) = 0 := fun a => (hx a).1
  have hy0 : ∀ a, constantCoeff (y a) = 0 := fun a => (hy a).1
  intro a
  refine ⟨cc_lemma_2 (ptc_elim_const hx0 hy0) (G.F a) (G.F_const a), ?_⟩
  refine int_lemma_3 (ptc_elim_const hx0 hy0) ?_ (G.F a) (G.F_int a)
  intro s
  cases s with
  | inl s => exact (hx s).2
  | inr s => exact (hy s).2
end ReciprocityTheory.ChartRestriction.G.Sh
