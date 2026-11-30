-- Prove2me | Theorems.hex_22.hex_ec.Thm_Formalism_MainNotions_Inhab_offW_false_shd
-- name    : Formalism.MainNotions.Inhab.offW_false_shd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:03:56.676381+00:00
-- url     : https://prove2.me/theorems/22ec8580-8e48-51dc-b121-93010735df7f
-- title:
--   Inhab: off W false shd
-- statement:
--   The Inhab construction uses the off W false shd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesAsm.lean#L130-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesAsm.lean#L130-L152

import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
import Definitions.hex_44.hex_ca.Def_Formalism_SharpRestriction_InertJacobiLevels_LambdaRealEqShiftedWeight
import Definitions.hex_31.hex_01.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesAsm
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

theorem Formalism.MainNotions.Inhab.offW_false_shd {D : D7} (L : SizeData₂ D) (offS : ℕ → ℕ → ℝ)
    (hS : ∀ j ∈ SizeData₂.lifts D, ∀ t : G.HH D, wj D j (tauOf D (false, t)) - (G.bL L t : ℝ) = offS j t.val)
    (j t : ℕ) :
    offW L j (false, D.R.ofNat t) = offShd D.R (D.host.TT.image Formalism.HC.Frame.A.val) L.sc offS j t := by sorry
