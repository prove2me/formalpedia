-- Prove2me | solution 1 for GlobalTheory.FibreInt.flatForm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:19:37.577497+00:00
-- url     : https://prove2.me/submissions/0a8dd9ad-901a-4a31-a91b-50da67852279

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapFlatDerivativeStatement
import Definitions.hex_34.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgePowerEqFactorialDetStatement
import Definitions.hex_cb.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumePeriodTorusEqDetImaginaryStatement
import Definitions.hex_18.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormFibreIntegralEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FibreInt
namespace GlobalTheory.FibreInt
theorem _root_.solution {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (τ : E → Matrix (Fin g) (Fin g) ℂ) (P u w : Pt E g) :
    om0 τ P ![u, w] = riem (dflat τ P u) (dflat τ P w) := rfl
end GlobalTheory.FibreInt
