-- Prove2me | Theorems.hex_3e.hex_9d.Thm_LateralTheory_Fin_SLayer_layer_statement_holds
-- name    : LateralTheory.Fin.SLayer.layer_statement_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:59.343759+00:00
-- url     : https://prove2.me/theorems/3e9dc225-1456-5db2-8d6e-93bcb0fd6f55
-- title:
--   SLayer: layer statement holds
-- statement:
--   The SLayer construction uses the layer statement holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/FinSLayer.lean#L4-L5
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/FinSLayer.lean#L4-L5

import Definitions.hex_94.hex_52.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SLayerCut
import Definitions.hex_27.hex_1e.Def_Development_EtaleCohomology_CyclotomicDiscriminants_FinSLayer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.SLayer

theorem LateralTheory.Fin.SLayer.layer_statement_holds : UpperTheory.V.ZK.SLayer := by sorry
