-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinTorusVanishing.torus_mul_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:17:07.780972+00:00
-- url     : https://prove2.me/submissions/3cbe869e-9455-44f4-9551-c9129447e78c

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a4.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformTorusVanishing
import Theorems.hex_45.hex_46.Thm_GlobalTheory_CompanionTheory_RankinTorusVanishing_diagonal_mul_diagonal_alt
import Theorems.hex_98.hex_07.Thm_GlobalTheory_CompanionTheory_RankinTorusVanishing_scalar_diagonal_mem_level_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinTorusVanishing
open Ad3 Ad3.R
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  {ψ : AddChar F Circle} {ω : Fˣ →* ℂˣ} {lam : ℂ} {W : GL (Fin 2) F → ℂ}
namespace GlobalTheory.CompanionTheory.RankinTorusVanishing
theorem _root_.solution (hT : TypeT lam W) (a : Fˣ) {u : Fˣ} (hu : ord (u : F) = 0) :
    W (dg2 (a * u) 1) = W (dg2 a 1) := by
  have h : (dg2 (a * u) 1 : GL (Fin 2) F) = dg2 a 1 * dg2 u 1 := by
    rw [diagonal_mul_diagonal_alt, one_mul]
  rw [h, hT.1 _ (scalar_diagonal_mem_level_zero hu)]
end GlobalTheory.CompanionTheory.RankinTorusVanishing
