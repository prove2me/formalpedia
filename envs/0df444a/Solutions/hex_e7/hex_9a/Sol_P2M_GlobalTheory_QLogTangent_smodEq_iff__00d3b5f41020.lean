-- Prove2me | solution 1 for P2M_GlobalTheory_QLogTangent_smodEq_iff__00d3b5f41020
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:46:16.66473+00:00
-- url     : https://prove2.me/submissions/f9155491-e6e1-4e18-a1c3-1589d5fc62cf

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_39.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffNmul
import Definitions.hex_85.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryOneSubstOfEndomorphism
import Definitions.hex_64.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffUpNmul
import Definitions.hex_2f.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHausdorffOfProjective
import Definitions.hex_69.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvAtNmulPowSelf
import Definitions.hex_ee.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteRingOfModule
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdSubOfDUnitEq
import Definitions.hex_ad.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupDualTangentOfQuasiLogarithm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QLogTangent
namespace GlobalTheory.QLogTangent
theorem _root_.solution {O : Type} [CommRing O] (p : O) (n : ℕ) (x y : O) :
    x ≡ y [SMOD (Ideal.span {p} ^ n • ⊤ : Submodule O O)] ↔ p ^ n ∣ x - y := by
  rw [SModEq.sub_mem, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton]
end GlobalTheory.QLogTangent
