-- Prove2me | Theorems.hex_06.hex_2d.Thm_Formalism_MainNotions_GlobalTheoryTheory_JGD_sig_pos
-- name    : Formalism.MainNotions.GlobalTheoryTheory.JGD.sig_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:18:07.693308+00:00
-- url     : https://prove2.me/theorems/062d3e90-153b-58a7-83f3-a9e7fa7dc7a5
-- title:
--   JGD: sig pos
-- statement:
--   The JGD construction uses the sig pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L448-L460
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L448-L460

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JGD
open Matrix NumberField
variable {n : Type} [Fintype n] [DecidableEq n]

theorem Formalism.MainNotions.GlobalTheoryTheory.JGD.sig_pos (J : Matrix n n ℂ) (p : ℕ) (h : Formalism.UG.HasSignature J p 0) (z : n → ℂ) (hz : z ≠ 0) :
    0 < (star z ⬝ᵥ (J *ᵥ z)).re := by sorry
