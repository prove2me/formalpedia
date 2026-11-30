-- Prove2me | Theorems.hex_23.hex_f2.Thm_Formalism_MainNotions_Inhab_TieHyp_latTied
-- name    : Formalism.MainNotions.Inhab.TieHyp.latTied
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:42:01.294287+00:00
-- url     : https://prove2.me/theorems/23f29b6a-a61c-5299-a280-44da00168ba2
-- title:
--   Tie Hyp: lat Tied
-- statement:
--   The Tie Hyp construction uses the lat Tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesAsm.lean#L95-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesAsm.lean#L95-L95

import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
import Definitions.hex_44.hex_ca.Def_Formalism_SharpRestriction_InertJacobiLevels_LambdaRealEqShiftedWeight
import Definitions.hex_31.hex_01.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesAsm
import Theorems.hex_93.hex_54.Thm_Formalism_MainNotions_Inhab_LatHyp_latTied

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits
open Formalism.MainNotions.Inhab.TieHyp
variable {D : D7} {gatT : GatTies D} {L0 : SizeData₂ D} {kapI : KapI} {ep : ℕ → ℕ} (H : TieHyp gatT L0 kapI ep)
  (K : G.Consts) (Cr : ℝ) (Λ : LatIn D)

theorem Formalism.MainNotions.Inhab.TieHyp.latTied : G.LatTied gatT (H.Gx K Cr Λ) (H.Gy K Cr Λ) := by sorry
