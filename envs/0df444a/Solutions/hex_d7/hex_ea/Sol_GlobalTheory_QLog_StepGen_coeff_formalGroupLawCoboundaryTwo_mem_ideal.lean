-- Prove2me | solution 1 for GlobalTheory.QLog.StepGen.coeff_formalGroupLawCoboundaryTwo_mem_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:22.667652+00:00
-- url     : https://prove2.me/submissions/cc20b06c-8d99-46b6-b735-e5811eeb2d14

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_95.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySymmCocycleModStatement
import Definitions.hex_b7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleModIdealEqCoboundaryQuasiLogStatement
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_2d.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalGroupLawLogWithLinearPartStatement
import Definitions.hex_55.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmDevissageGenerationStep
import Theorems.hex_bd.hex_ab.Thm_GlobalTheory_QLog_StepGen_map_formalGroupLawCoboundaryTwo
import Theorems.hex_22.hex_cd.Thm_GlobalTheory_QLog_StepGen_formalGroupLawCoboundaryTwo_zero
import Theorems.hex_bb.hex_44.Thm_GlobalTheory_QLog_StepGen_cc_map
import Theorems.hex_5d.hex_43.Thm_GlobalTheory_QLog_StepGen_mem_iff_map
import Theorems.hex_7a.hex_bd.Thm_GlobalTheory_CocLift_map_formalGroupLawCoboundaryTwo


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
theorem _root_.solution {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R}
    (h : ∀ i, constantCoeff (μ i) = 0) (J : Ideal R) {r : MvPowerSeries (Fin d ⊕ Fin d) R}
    (hr : ∀ α, coeff α r ∈ J) : ∀ α, coeff α (cob2 μ r) ∈ J := by
  rw [mem_iff_map] at hr ⊢
  rw [map_formalGroupLawCoboundaryTwo _ h, hr, formalGroupLawCoboundaryTwo_zero fun i => cc_map _ (h i)]
end GlobalTheory.QLog.StepGen
