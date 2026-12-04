-- Prove2me | solution 2 for GlobalTheory.QLog.StepGen.swap_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:30:46.370175+00:00
-- url     : https://prove2.me/submissions/2b2a2b9f-587e-4144-ab44-8924957cccdf

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_95.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySymmCocycleModStatement
import Definitions.hex_b7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleModIdealEqCoboundaryQuasiLogStatement
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_2d.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalGroupLawLogWithLinearPartStatement
import Definitions.hex_55.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmDevissageGenerationStep
import Theorems.hex_14.hex_96.Thm_GlobalTheory_QLog_StepGen_at2_zero
import Theorems.hex_23.hex_79.Thm_GlobalTheory_QLog_StepGen_map_swap
import Theorems.hex_5d.hex_43.Thm_GlobalTheory_QLog_StepGen_mem_iff_map
import Theorems.hex_d1.hex_52.Thm_GlobalTheory_CocLift_map_swap
import Theorems.hex_84.hex_46.Thm_GlobalTheory_QLog_LogLin_map_swap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.StepGen
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ} {σ τ : Type}
namespace GlobalTheory.QLog.StepGen
theorem _root_.solution (J : Ideal R) {r : MvPowerSeries (Fin d ⊕ Fin d) R}
    (hr : ∀ α, coeff α r ∈ J) : ∀ α, coeff α (swap r) ∈ J := by
  rw [mem_iff_map] at hr ⊢
  rw [map_swap, hr]
  exact at2_zero (fun _ => constantCoeff_X _) (fun _ => constantCoeff_X _)
end GlobalTheory.QLog.StepGen
