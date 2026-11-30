-- Prove2me | solution 1 for GroundTheory.Automorphic.Measures.modularCharacter_borel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:26:14.231122+00:00
-- url     : https://prove2.me/submissions/9fb6af75-6136-43f8-872f-918acbb2f913

import Mathlib
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_74.hex_4a.Def_GroundTheory_AutomorphicForms_MeasuresParabolic
import Theorems.hex_b0.hex_4c.Thm_GroundTheory_Automorphic_Measures_modularCharacter_blockUpper_of_mem_borel
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_c5.hex_cc.Thm_GroundTheory_Automorphic_Measures_modulus_ne_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Measure Topology Filter Set ValuativeRel Iwasawa
open scoped NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.Measures
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (n : ℕ) {α : Type*} [LinearOrder α] (β : Fin n → α)
variable {F n β}
namespace GroundTheory.Automorphic.Measures
theorem _root_.solution (b : blockUpper F n (id : Fin n → Fin n)) :
    modularCharacter b = ∏ i : Fin n,
      modulus (((b : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i i) ^ ((n : ℤ) - 1 - 2 * i) := by
  classical
  rw [modularCharacter_blockUpper_of_mem_borel b b.2]
  set f : Fin n → ℝ≥0 := fun i => modulus (((b : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i i)
  have hf : ∀ i, f i ≠ 0 := fun i => modulus_ne_zero (apply_self_ne_zero_of_mem_borel F n b.2 i)
  have hsub : ∀ g : Fin n × Fin n → ℝ≥0,
      ∏ s : ParabolicIndex n (id : Fin n → Fin n), g s.1 =
        ∏ i : Fin n, ∏ j : Fin n, if i ≤ j then g (i, j) else 1 := by
    intro g
    rw [← Finset.prod_subtype (Finset.univ.filter fun ij : Fin n × Fin n => ¬ ij.2 < ij.1)
      (by simp), Finset.prod_filter, Fintype.prod_prod_type]
    simp only [not_lt]
  change ∏ s : ParabolicIndex n (id : Fin n → Fin n), f s.1.1 / f s.1.2 = _
  rw [Finset.prod_div_distrib, hsub (fun ij => f ij.1), hsub (fun ij => f ij.2),
    Finset.prod_comm (f := fun i j => if i ≤ j then f j else 1)]
  have h1 : ∀ i : Fin n, (∏ j : Fin n, if i ≤ j then f i else 1) = f i ^ (n - i) := by
    intro i
    rw [← Finset.prod_filter, Finset.prod_const, Finset.filter_le_eq_Ici, Fin.card_Ici]
  have h2 : ∀ j : Fin n, (∏ i : Fin n, if i ≤ j then f j else 1) = f j ^ ((j : ℕ) + 1) := by
    intro j
    rw [← Finset.prod_filter, Finset.prod_const, Finset.filter_ge_eq_Iic, Fin.card_Iic]
  simp only [h1, h2]
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hf i)]
  congr 1
  have := i.is_lt
  push_cast [Nat.cast_sub this.le]
  ring
end GroundTheory.Automorphic.Measures
