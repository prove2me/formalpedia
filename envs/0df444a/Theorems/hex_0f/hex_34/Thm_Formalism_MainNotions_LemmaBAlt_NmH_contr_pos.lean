-- Prove2me | Theorems.hex_0f.hex_34.Thm_Formalism_MainNotions_LemmaBAlt_NmH_contr_pos
-- name    : Formalism.MainNotions.LemmaBAlt.NmH_contr_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:14:38.712489+00:00
-- url     : https://prove2.me/theorems/0f3413e3-53a9-530d-920e-18678b6c6fa5
-- title:
--   Lemma BAlt: Nm H contr pos
-- statement:
--   The Lemma BAlt construction uses the Nm H contr pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/NmHContrPos.lean#L38-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/NmHContrPos.lean#L38-L57

import Definitions.hex_ca.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColOKOfPath
import Definitions.hex_cb.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_NmHContrPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.NmH_contr_pos {c : ℤ} (hc : 1 ≤ c) {hP hN : ℕ} (hP' : hP = hN + 1) {J : Finset (Fin (r + K))} {m : Fin (r + K)}
    (hm : m ∉ J) (hmr : m.val < r ↔ hP ≤ r) (H : NmH c hP (insert m J)) : NmH c hN J := by sorry
