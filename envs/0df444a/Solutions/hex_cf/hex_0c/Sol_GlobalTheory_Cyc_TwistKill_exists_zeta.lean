-- Prove2me | solution 1 for GlobalTheory.Cyc.TwistKill.exists_zeta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:02:43.303634+00:00
-- url     : https://prove2.me/submissions/d40afbb6-0c7c-41f9-ae62-25e855ad8057

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_fc.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicNormZpowSubOnePadicValIntStatement
import Definitions.hex_5b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorPropertiesStatement
import Definitions.hex_40.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDecompositionCompletedCyclotomicIntegersStatement
import Definitions.hex_59.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerGeneratorMatrixPerturbationStatement
import Definitions.hex_6e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTateMaximalIdealKillsFirstCohomologyStatement
import Definitions.hex_e2.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerFixedIffMemCompletedIntegersStatement
import Definitions.hex_c3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTwistCocycleCoboundary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.TwistKill
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.TwistKill
theorem _root_.solution (K : FinExt l) (s : ℕ) (hs : 1 ≤ s) :
    ∃ ζ : PadicComplex l, IsPrimitiveRoot ζ l ∧ ζ ∈ inC (Ks K s) ∧
      ‖(l : PadicComplex l)‖ ≤ ‖ζ - 1‖ := by
  have hp : l.Prime := Fact.out
  haveI : NeZero l := ⟨hp.ne_zero⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Om l) l
  have hz' : IsPrimitiveRoot (z : PadicComplex l) l :=
    hz.map_of_injective (f := algebraMap (Om l) (PadicComplex l)) (RingHom.injective _)
  refine ⟨z, hz', ⟨z, ?_, rfl⟩, ?_⟩
  · apply (show _ ≤ Ks K s from le_sup_right)
    apply IntermediateField.subset_adjoin
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
    simp [pow_add, pow_mul, hz.pow_eq_one]
  · generalize (z : PadicComplex l) = ζ at hz'
    have hn : ‖ζ‖ = 1 := by
      have := congrArg norm hz'.pow_eq_one
      rw [norm_pow, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).1 this
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hp.two_le
    have hm' : l = (m + 1) + 1 := by omega
    have h2 : IsPrimitiveRoot ζ ((m + 1) + 1) := hm' ▸ hz'
    have h3 := h2.prod_one_sub_pow_eq_order
    have h4 : (l : PadicComplex l) = ((m + 1 : ℕ) : PadicComplex l) + 1 := by
      rw [← Nat.cast_succ]; exact congrArg Nat.cast hm'
    rw [h4, ← h3, Finset.prod_range_succ', norm_mul, norm_prod, norm_sub_rev ζ]
    simp only [zero_add, pow_one]
    refine mul_le_of_le_one_left (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _) ?_)
    intro i _
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    simp [hn]
end GlobalTheory.Cyc.TwistKill
