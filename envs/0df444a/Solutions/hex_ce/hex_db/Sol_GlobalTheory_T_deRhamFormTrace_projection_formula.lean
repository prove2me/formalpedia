-- Prove2me | solution 1 for GlobalTheory.T.deRhamFormTrace_projection_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:16:58.612717+00:00
-- url     : https://prove2.me/submissions/fe4b2c1a-6f80-40da-9f96-b743c3072249

import Mathlib
import Definitions.hex_d5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamFormTraceProjectionFormula
import Mathlib
import Definitions.hex_63.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KaehlerOneFormsToExtensionDeRhamMulSelf
import Definitions.hex_1c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamFormTraceProjectionFormulaStatement
import Theorems.hex_dd.hex_b7.Thm_GlobalTheory_W1_trDR_projection


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.W1 GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [FiniteDimensional K L], ∀ (α : DR k K) (β : DR k L), trDR k K L (mapDR k K L α * β) = α * trDR k K L β ∧ trDR k K L (β * mapDR k K L α) = trDR k K L β * α := by
  first | (exact @GlobalTheory.W1.trDR_projection) | (exact GlobalTheory.W1.trDR_projection) | (intros; apply GlobalTheory.W1.trDR_projection <;> assumption)
end _root_.GlobalTheory.T
