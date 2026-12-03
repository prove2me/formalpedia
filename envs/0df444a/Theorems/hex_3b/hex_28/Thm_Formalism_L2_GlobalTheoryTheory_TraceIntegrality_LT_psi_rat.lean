-- Prove2me | Theorems.hex_3b.hex_28.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_psi_rat
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.psi_rat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:50:14.719348+00:00
-- url     : https://prove2.me/theorems/3b286f07-c99b-5742-b22d-816c493d2c1c
-- title:
--   LT: psi rat
-- statement:
--   The LT construction uses the psi rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTEmb.lean#L86-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTEmb.lean#L86-L91

import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_9b.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTAmgm
import Definitions.hex_7f.hex_63.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
open Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.psi_rat {S : HSpace E} (M : Model S) (r : ℚ) (x : S.V) : psi M ((r : E) • x) = (r : ℝ) • psi M x := by sorry
