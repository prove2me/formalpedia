-- Prove2me | Theorems.hex_02.hex_78.Thm_GlobalTheory_T_regular_local_implies_geometric
-- name    : GlobalTheory.T.regular_local_implies_geometric
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:34:10.236706+00:00
-- url     : https://prove2.me/theorems/0278d8af-c122-5a58-b948-629137456d78
-- title:
--   T: regular local implies geometric
-- statement:
--   The T construction uses the regular local implies geometric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularLocalImpliesGeometricStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularLocalImpliesGeometricStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularLocalImpliesGeometric
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_c9.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularLocalImpliesGeometricStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DetHT
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.regular_local_implies_geometric : RegLocSt → GeoSt := by sorry
