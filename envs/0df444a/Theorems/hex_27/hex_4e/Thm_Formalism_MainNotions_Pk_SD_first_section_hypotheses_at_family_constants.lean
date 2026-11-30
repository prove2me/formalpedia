-- Prove2me | Theorems.hex_27.hex_4e.Thm_Formalism_MainNotions_Pk_SD_first_section_hypotheses_at_family_constants
-- name    : Formalism.MainNotions.Pk.SD.first_section_hypotheses_at_family_constants
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:47:24.646185+00:00
-- url     : https://prove2.me/theorems/274e6441-f256-4bbb-8829-05ad42bca52e
-- title:
--   SD: first section hypotheses at family constants
-- statement:
--   The SD construction uses the first section hypotheses at family constants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/FirstSectionHypothesesAtFamilyConstants.lean#L9-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/FirstSectionHypothesesAtFamilyConstants.lean#L9-L70

import Definitions.hex_6b.hex_1f.Def_Formalism_SharpRestriction_SmoothDesignExistence_ClosedLinkSOfClosedPeriodAndFiltration
import Definitions.hex_46.hex_39.Def_Formalism_SharpRestriction_SmoothDesignExistence_FirstSectionHypothesesAtFamilyConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.Pk.SD
open Formalism.BasicNotions Formalism.MainNotions.S

theorem Formalism.MainNotions.Pk.SD.first_section_hypotheses_at_family_constants {eps : ℝ} (Fm : FamP eps) (hR : S.ResidualStandingConditions Fm) :
    OwnEv Fm fun C' Cl x i => StandingHypotheses (Fm.D x i) (Fm.L x i) C' Cl (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu := by sorry
