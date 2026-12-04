-- Prove2me | Theorems.hex_02.hex_9d.Thm_GroundTheory_Global_Elliptic_shortModel_map
-- name    : GroundTheory.Global.Elliptic.shortModel_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:47:02.787548+00:00
-- url     : https://prove2.me/theorems/029d217f-eba0-5305-a7a3-f60b165d0334
-- title:
--   Elliptic: short Model map
-- statement:
--   The Elliptic construction uses the short Model map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremModels.lean#L67-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremModels.lean#L67-L79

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
variable [CharZero F]
variable [CharZero F']

theorem GroundTheory.Global.Elliptic.shortModel_map (f : F →+* F') (j : F) : (shortModel j).map f = shortModel (f j) := by sorry
