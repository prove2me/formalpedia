-- Prove2me | solution 2 for GlobalTheory.MomT.CosetBar.char_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:04.510117+00:00
-- url     : https://prove2.me/submissions/bd567b5a-dd09-4f96-9b7c-4b58450b378c

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqOfSelfDualAlternatingStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_3f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrimeStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_d0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRationalStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_7c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSumStatement
import Definitions.hex_63.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShapeStatement
import Definitions.hex_99.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexNeZeroOfSmul
import Theorems.hex_3e.hex_3b.Thm_GlobalTheory_MomT_CosetBar_mem_of_coprime
import Theorems.hex_29.hex_a3.Thm_GlobalTheory_MomT_CosetBar_brkE_add_left
import Theorems.hex_25.hex_96.Thm_GlobalTheory_T_addSubgroup_reps_existence_card_sum
import Theorems.hex_1a.hex_c9.Thm_GlobalTheory_T_weylHeisenbergOperator_calculus_rational


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.CosetBar
variable {X : Fields} (A : Amb X) {a b : ℕ}
namespace GlobalTheory.MomT.CosetBar
theorem _root_.solution (M : AddSubgroup (HomE X.E a b)) (hsd : ∀ x, x ∈ M ↔ ∀ y ∈ M, ∃ n : ℤ, imH A x y = n)
    (hadj : ∀ (r : X.E) (x y : HomE X.E a b), imH A (r • x) y = imH A x (star r • y))
    {u : X.E} (hu : u * star u = 1) {p N₁ : ℕ} (hpu : ∀ y ∈ M, (p : X.E) • u • y ∈ M) (hN : Nat.Coprime N₁ p)
    {R : Finset (HomE X.E a b)} (hR : IsReps M (scl ((N₁ : X.E) * u) M) R) {s : HomE X.E a b} (hs : (N₁ : X.E) • s ∈ M) :
    ∑ y ∈ R, brkE A y s = 0 ∨ (∑ y ∈ R, brkE A y s = R.card ∧ (N₁ : X.E) • s ∈ scl u M) := by
  have h6 := (GlobalTheory.T.weylHeisenbergOperator_calculus_rational X A a b).2.2.2.2.2.1
  have h := (GlobalTheory.T.addSubgroup_reps_existence_card_sum _).2.2.2.1 ℂ M _ R (fun y => brkE A y s) hR (fun x _ y _ => brkE_add_left A x y s) (by
    rintro _ ⟨m, hm, rfl⟩ hM
    change ((N₁ : X.E) * u) • m ∈ M at hM
    change brkE A (((N₁ : X.E) * u) • m) s = 1
    rw [mul_smul] at hM ⊢
    rw [h6, ← star_natCast, ← hadj]
    exact (hsd _).1 hs _ (mem_of_coprime M hN hM (hpu m hm)))
  by_cases hc : ∀ y ∈ scl ((N₁ : X.E) * u) M, brkE A y s = 1
  · refine Or.inr ⟨h.1 hc, (star u * N₁) • s, (hsd _).2 fun m hm => ?_, ?_⟩
    · rw [hadj, star_mul, star_star, star_natCast, ← h6]
      exact hc _ ⟨m, hm, rfl⟩
    · change u • (star u * N₁) • s = _
      rw [smul_smul, ← mul_assoc, hu, one_mul]
  · exact Or.inl (h.2 hc)
end GlobalTheory.MomT.CosetBar
