-- Prove2me | Theorems.hex_03.hex_17.Thm_GlobalTheory_UPel_HT_Gen_GDatum_tmul_one_injective
-- name    : GlobalTheory.UPel.HT.Gen.GDatum.tmul_one_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:38:43.946189+00:00
-- url     : https://prove2.me/theorems/03177d7b-d78d-53b1-b4cf-34b8f5cab428
-- title:
--   GDatum: tmul one injective
-- statement:
--   The GDatum construction uses the tmul one injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSimpleRingOfCentralIdem.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSimpleRingOfCentralIdem.lean#L19-L23

import Mathlib
import Definitions.hex_d1.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGDatumOneOneOne
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsReducedTensorIntNumberField
import Definitions.hex_33.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfCentralIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open NumberField
open scoped TensorProduct

theorem GlobalTheory.UPel.HT.Gen.GDatum.tmul_one_injective (G : GDatum) : Function.Injective (fun o : G.O => (1 : ℚ) ⊗ₜ[ℤ] o) := by sorry
