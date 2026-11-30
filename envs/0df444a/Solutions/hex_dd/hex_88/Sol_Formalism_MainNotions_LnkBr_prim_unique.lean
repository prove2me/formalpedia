-- Prove2me | solution 1 for Formalism.MainNotions.LnkBr.prim_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:27:20.572762+00:00
-- url     : https://prove2.me/submissions/059c25e5-53ae-4f7c-a5ef-196f49759f57

import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
import Definitions.hex_39.hex_f3.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_WeightedSlopeExcessDecomposition
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_c1.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_ZetaZeroFreeRegion
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_be.hex_ca.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_d8.hex_0b.Def_Development_AutomorphicArithmetic_ConductorsKronecker_RecSurj
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_c9.hex_1d.Def_Development_AutomorphicArithmetic_ConductorsKronecker_ChCond
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_88.hex_cb.Def_Development_AutomorphicArithmetic_PrimitiveCosets_hostFactsS
import Definitions.hex_66.hex_ea.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_ChBalance
import Definitions.hex_c6.hex_df.Def_Lemmata_GeneralBFactLeftBisAlt_Imports
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
import Theorems.hex_bf.hex_0e.Thm_P2M_UpperTheory_Comparison__hostFactsS_fb5313d5199c
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LnkBr
open DirichletCharacter Filter
namespace Formalism.MainNotions.LnkBr
theorem _root_.solution {N1 N2 : ℕ} [NeZero N1] [NeZero N2] (χ1 : DirichletCharacter ℂ N1)
    (χ2 : DirichletCharacter ℂ N2) (h1 : χ1.IsPrimitive) (h2 : χ2.IsPrimitive) (M : ℕ) (hM : M ≠ 0)
    (h : ∀ p : ℕ, p.Prime → ¬ p ∣ M → χ1 (p : ZMod N1) = χ2 (p : ZMod N2)) :
    (∀ n : ℕ, χ1 (n : ZMod N1) = χ2 (n : ZMod N2)) ∧ (χ1 = 1 ↔ χ2 = 1) := by
  have hN : N1 * N2 * M ≠ 0 := mul_ne_zero (mul_ne_zero (NeZero.ne N1) (NeZero.ne N2)) hM
  have : NeZero (N1 * N2 * M) := ⟨hN⟩
  have d1 : N1 ∣ N1 * N2 * M := ⟨N2 * M, by ring⟩
  have d2 : N2 ∣ N1 * N2 * M := ⟨N1 * M, by ring⟩
  have d3 : M ∣ N1 * N2 * M := ⟨N1 * N2, by ring⟩
  have key : changeLevel d1 χ1 = changeLevel d2 χ2 := by
    ext u
    obtain ⟨p, -, hpp, hpu⟩ := Nat.forall_exists_prime_gt_and_eq_mod u.isUnit 0
    have hcop : p.Coprime (N1 * N2 * M) := by
      rw [← ZMod.isUnit_iff_coprime, hpu]; exact u.isUnit
    have hpM : ¬ p ∣ M := fun hd => (Nat.Prime.coprime_iff_not_dvd hpp).1 hcop (hd.trans d3)
    rw [changeLevel_eq_cast_of_dvd, changeLevel_eq_cast_of_dvd, ← hpu, ZMod.cast_natCast d1,
      ZMod.cast_natCast d2]
    exact h p hpp hpM
  have c1 : conductor (changeLevel d1 χ1) = N1 := by rw [conductor_changeLevel]; exact h1
  have c2 : conductor (changeLevel d2 χ2) = N2 := by rw [conductor_changeLevel]; exact h2
  have hEq : N1 = N2 := c1.symm.trans ((congrArg conductor key).trans c2)
  subst hEq
  have : χ1 = χ2 := changeLevel_injective d1 key
  subst this
  exact ⟨fun _ => rfl, Iff.rfl⟩
end Formalism.MainNotions.LnkBr
