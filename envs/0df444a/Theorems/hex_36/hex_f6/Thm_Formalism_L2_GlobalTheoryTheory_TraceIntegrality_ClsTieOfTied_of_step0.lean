-- Prove2me | Theorems.hex_36.hex_f6.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_ClsTieOfTied_of_step0
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.ClsTieOfTied_of_step0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:35:36.600222+00:00
-- url     : https://prove2.me/theorems/36f61131-c126-5cb5-a201-4ebb7b89fb79
-- title:
--   Trace Integrality: Cls Tie Of Tied of step0
-- statement:
--   The Trace Integrality construction uses the Cls Tie Of Tied of step0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrames.lean#L142-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrames.lean#L142-L146

import Definitions.hex_f0.hex_62.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrSep
import Definitions.hex_67.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrGen
import Definitions.hex_b2.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieAll
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_49.hex_7e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.L2.GlobalTheoryTheory.Comp
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
open Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.ClsTieOfTied_of_step0 (h0 : ∀ (D : D7), FullTied D → ∀ u, FramesStep D u 0) : ClassCompatibilityOfRowCompatibility := by sorry
