-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DampedZetaMajorant.Iter.mp_det_hI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:19:49.609337+00:00
-- url     : https://prove2.me/submissions/474e209a-18e3-4420-b5f7-b35b96c5fd24

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_5f.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegrandEqIteratedIntegral
import Theorems.hex_39.hex_46.Thm_GlobalTheory_CompanionTheory_DampedZetaMajorant_Iter_mp_add
import Theorems.hex_7c.hex_0d.Thm_GlobalTheory_CompanionTheory_DampedZetaMajorant_Iter_mp_mul
import Theorems.hex_d8.hex_f9.Thm_GlobalTheory_CompanionTheory_DampedZetaMajorant_Iter_modulus_det_integral_GL2_eq_one
import Theorems.hex_11.hex_31.Thm_GlobalTheory_CompanionTheory_DampedZetaMajorant_Iter_det_diagonal_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.DampedZetaMajorant.Iter
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.DampedZetaMajorant.Iter
theorem _root_.solution (p : Fˣ × Fˣ × GL (Fin 2) F) (hp : p.2.2 ∈ K2 F) (z : ℂ) :
    mp (GeneralLinearGroup.det (hI p)) z = mp p.1 z * mp p.2.1 (2 * z) := by
  rw [hI, map_mul, det_diagonal_two, mp_mul, modulus_det_integral_GL2_eq_one hp, mp_mul, mp_mul, two_mul, mp_add]
  ring
end GlobalTheory.CompanionTheory.DampedZetaMajorant.Iter
