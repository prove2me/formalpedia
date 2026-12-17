-- Prove2me | solution 1 for GlobalTheory.T.generators_result
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:19:02.056473+00:00
-- url     : https://prove2.me/submissions/e2d27ce5-ea82-4814-9cb0-20c759d96053

import Mathlib
import Definitions.hex_a1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratorsResult
import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_55.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratorsResultStatement
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_HalfGeo_GensProof_gens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HalfGeo
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GensSt := by
  first | exact @GlobalTheory.HalfGeo.GensProof.gens | exact GlobalTheory.HalfGeo.GensProof.gens | (intros; apply GlobalTheory.HalfGeo.GensProof.gens <;> assumption)
end _root_.GlobalTheory.T
