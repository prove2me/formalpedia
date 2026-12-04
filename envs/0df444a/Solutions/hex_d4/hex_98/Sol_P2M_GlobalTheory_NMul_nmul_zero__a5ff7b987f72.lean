-- Prove2me | solution 1 for P2M_GlobalTheory_NMul_nmul_zero__a5ff7b987f72
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:44:20.962561+00:00
-- url     : https://prove2.me/submissions/4a1b65d0-2d5d-4e4c-8826-f72bf328a3e2

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_cf.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawPointsCommMonoidSubstHomStatement
import Definitions.hex_ae.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawNatMultipleAddMulLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NMul
variable {R : Type} [CommRing R] {d : ℕ}
namespace GlobalTheory.NMul
theorem _root_.solution (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R) :
    nmul μ 0 = fun _ => 0 := rfl
end GlobalTheory.NMul
