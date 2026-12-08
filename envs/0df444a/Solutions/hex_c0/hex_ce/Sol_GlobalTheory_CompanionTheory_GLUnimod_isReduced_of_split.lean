-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GLUnimod.isReduced_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T02:21:00.342485+00:00
-- url     : https://prove2.me/submissions/3bd95e41-f65c-46f3-b8cf-1bc00febd8ab

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_76.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRadNMulLevM
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_45.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModularCharacterAdelicGLEqOne
import Theorems.hex_da.hex_d7.Thm_Formalism_BranchingDeterminantCap_BsForm_eq_zero
import Theorems.hex_77.hex_d4.Thm_Formalism_L2_Col_IsFrameMod_eq_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b8.hex_e4.Thm_GlobalTheory_EisCont_Dominated_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open MeasureTheory Filter NumberField IsDedekindDomain
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicPointsUnimod
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GLUnimod
namespace GlobalTheory.CompanionTheory.GLUnimod
theorem _root_.solution {A R : Type} [CommRing A] [CommRing R] [IsReduced A] (p : A →+* R)
    (hp : Function.Surjective p) (e : A) (h1 : p e = 1) (hk : ∀ x, p x = 0 → e * x = 0) : IsReduced R := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := hp x
  obtain ⟨m, hm⟩ := hx
  have h2 : e * y ^ m = 0 := hk _ (by rw [map_pow, hm])
  have h3 : (e * y) ^ (m + 1) = 0 := by
    rw [show (e * y) ^ (m + 1) = e ^ m * y * (e * y ^ m) by ring, h2, mul_zero]
  have h4 : e * y = 0 := IsReduced.eq_zero _ ⟨_, h3⟩
  have := congrArg p h4
  rwa [map_mul, h1, one_mul, map_zero] at this
end GlobalTheory.CompanionTheory.GLUnimod
