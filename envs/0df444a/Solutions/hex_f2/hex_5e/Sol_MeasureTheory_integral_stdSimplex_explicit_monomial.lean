-- Prove2me | solution 1 for MeasureTheory.integral_stdSimplex_explicit_monomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:04:49.515643+00:00
-- url     : https://prove2.me/submissions/a8001e67-a982-4deb-b032-d51f404c95f0

module
public import Definitions.hex_ce.hex_65.Def_StdSimplexMeasure_Integral_Slicing
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
public import Definitions.hex_c1.hex_f4.Def_StdSimplexMeasure_PositiveSimplex
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_60.hex_77.Def_StdSimplexMeasure_EuclideanCrossSection
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_d7.hex_9a.Def_StdSimplexMeasure_Integral_Monomial
public import Theorems.hex_33.hex_c5.Thm_MeasureTheory_integral_stdSimplex_explicit_monomial_succ
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_94.hex_4a.Thm_MeasureTheory_integral_stdSimplex_unique
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open Fintype (card)
public section
noncomputable section
open MeasureTheory
open Measure MeasureTheory
universe u
variable {ι : Type u} [Fintype ι]
open scoped Classical
namespace MeasureTheory
theorem _root_.solution (m : ι → ℕ) [Nonempty ι] :
    ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι, (∏ i, u i ^ m i) ∂stdSimplexMeasure =
      (∏ i, Nat.factorial (m i)) / (Nat.factorial (card ι + (∑ i, m i) - 1) : ℝ) := by
  classical
  suffices h : ∀ n : ℕ, ∀ (α : Type u) [Fintype α], card α = n →
      ∀ (a : α → ℕ), Nonempty α →
        ∫ u in Convexity.StdSimplex.coordinateSet ℝ α, (∏ j, u j ^ a j) ∂stdSimplexMeasure =
          (∏ j, Nat.factorial (a j)) /
            (Nat.factorial (card α + (∑ j, a j) - 1) : ℝ) by
    exact h (card ι) ι rfl m inferInstance
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro α _ hα a hne
      let : Nonempty α := hne
      cases subsingleton_or_nontrivial α with
      | inl hs =>
          let : Unique α := ⟨⟨Classical.choice hne⟩, fun x => hs.elim x _⟩
          rw [integral_stdSimplex_unique]
          simp
          field_simp
      | inr hn =>
          let : Nontrivial α := hn
          let i : α := Classical.choice hne
          rw [integral_stdSimplex_explicit_monomial_succ i a]
          have hlt : card {j : α // j ≠ i} < n := by
            rw [← hα, Fintype.card_subtype_compl]
            exact Nat.sub_lt (Fintype.card_pos_iff.mpr hne) Nat.zero_lt_one
          have hsub : Nonempty {j : α // j ≠ i} := by
            obtain ⟨j, hj⟩ := exists_ne i
            exact ⟨⟨j, hj⟩⟩
          rw [ih (card {j : α // j ≠ i}) hlt {j : α // j ≠ i} rfl
            (fun j => a j.val) hsub]
          have hsum : ∑ j, a j = a i + ∑ q : {j : α // j ≠ i}, a q.val :=
            Fintype.sum_eq_add_sum_subtype_ne a i
          have hcardsub : card {j : α // j ≠ i} = card α - 1 := by
            simpa using card_subtype_compl (fun j : α => j = i)
          have hidx : card {j : α // j ≠ i} +
              (∑ q : {j : α // j ≠ i}, a q.val) - 1 =
              card α + (∑ j, a j) - 2 - a i := by
            rw [hcardsub, hsum]
            have hc : 2 ≤ card α := Nat.succ_le_iff.mpr Fintype.one_lt_card
            omega
          rw [hidx, Fintype.prod_eq_mul_prod_subtype_ne _ i]
          field_simp
          norm_cast
end MeasureTheory
