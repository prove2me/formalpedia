-- Prove2me | solution 2 for GlobalTheory.KerStd.AdBas.int_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:19:21.195172+00:00
-- url     : https://prove2.me/submissions/909c1792-55dd-416a-9f37-8f4a766b11be

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_19.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsRBasisOfLocBasis
import Definitions.hex_4e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormTauEmbPosPlConjEq
import Definitions.hex_0f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartnerPlaceInvolutiveNormConjEqStatement
import Definitions.hex_4c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsStandardBasesLatticeAtPlaceOfAdaptedBases
import Theorems.hex_b6.hex_6e.Thm_GlobalTheory_JetTieCompare_mem_int_iff
import Theorems.hex_6e.hex_7a.Thm_GlobalTheory_Proof_IdempotentLatticeSequence_mem_int_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.AdBas
open GlobalTheory.JetTieCompare
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.KerStd.AdBas
theorem _root_.solution {n : ℕ} (r c : Fin n → ℂ_[p]) (hr : ∀ k, ‖r k‖ ≤ 1) (hc : ∀ k, ‖c k‖ ≤ 1) :
    ‖∑ k, r k * c k‖ ≤ 1 :=
  (mem_int_iff _).1 (sum_mem fun k _ => mul_mem ((mem_int_iff _).2 (hr k)) ((mem_int_iff _).2 (hc k)))
end GlobalTheory.KerStd.AdBas
