-- Prove2me | Theorems.hex_42.hex_8b.Thm_GroundTheory_Global_Elliptic_ofJ_map
-- name    : GroundTheory.Global.Elliptic.ofJ_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:46:57.79253+00:00
-- url     : https://prove2.me/theorems/428bb045-adde-5f7d-913d-f45a08709623
-- title:
--   Elliptic: of J map
-- statement:
--   The Elliptic construction uses the of J map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremModels.lean#L16-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremModels.lean#L16-L37

import Mathlib
import Definitions.hex_50.hex_1a.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldModels
import Definitions.hex_aa.hex_cc.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField Module IntermediateField WeierstrassCurve GroundTheory.Arith.Abelian
variable {F F' : Type*} [Field F] [Field F']

theorem GroundTheory.Global.Elliptic.ofJ_map [DecidableEq F] [DecidableEq F'] (f : F →+* F') (j : F) :
    (ofJ j).map f = ofJ (f j) := by sorry
