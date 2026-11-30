-- Prove2me | Theorems.hex_48.hex_57.Thm_P2M_Formalism_MainNotions_SelectionLemmas_Pf_T_dplus_le_beA__2cff2cf4c014
-- name    : P2M_Formalism_MainNotions_SelectionLemmas_Pf_T_dplus_le_beA__2cff2cf4c014
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:04:47.438616+00:00
-- url     : https://prove2.me/theorems/4857df60-b289-58d5-a17c-a6968c3532bf
-- title:
--   P2 M Formalism Main Notions Selection Lemmas Pf T dplus le be A  2cff2cf4c014: P2 M Formalism Main Notions Selection Lemmas Pf T dplus le be A  2cff2cf4c014
-- statement:
--   The P2 M Formalism Main Notions Selection Lemmas Pf T dplus le be A  2cff2cf4c014 construction uses the P2 M Formalism Main Notions Selection Lemmas Pf T dplus le be A  2cff2cf4c014 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DplusLeBeA.lean#L129-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DplusLeBeA.lean#L129-L134

import Definitions.hex_f3.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_WindowSmall
import Definitions.hex_ab.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DplusLeBeA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {N r K : ℕ}
variable {n0 : ℕ} {LL : Letters (Fin N)} {B : Fin N → ℕ} {od : Fin N → Fin N} {bb : Fin N → ℝ} {a La : ℝ} {p : ℕ}

theorem P2M_Formalism_MainNotions_SelectionLemmas_Pf_T_dplus_le_beA__2cff2cf4c014 (t : ℕ) (ht : t ≤ n0) : dplus LL B t ≤ beA n0 B := by sorry

alias «Formalism».«MainNotions».«SelectionLemmas».«Pf».«T».«dplus_le_beA'» := P2M_Formalism_MainNotions_SelectionLemmas_Pf_T_dplus_le_beA__2cff2cf4c014
