-- Prove2me | Theorems.hex_16.hex_49.Thm_Formalism_MainNotions_BridgeLemma_cIdFlag_of_tie
-- name    : Formalism.MainNotions.BridgeLemma.cIdFlag_of_tie
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:53:39.665835+00:00
-- url     : https://prove2.me/theorems/164943ac-b308-5c80-b01b-0b3e02020f1d
-- title:
--   Bridge Lemma: c Id Flag of tie
-- statement:
--   The Bridge Lemma construction uses the c Id Flag of tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/IdentityCellAdmissibleOfNormalisation.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/IdentityCellAdmissibleOfNormalisation.lean#L14-L16

import Definitions.hex_88.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfLift
import Definitions.hex_5f.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdLift
import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
variable {D : D7}

theorem Formalism.MainNotions.BridgeLemma.cIdFlag_of_tie (X : TermTie D)
    (hTg : ∀ u : D.what₂.Word, (D.mem u).A.T ≠ D.host.g 0 ∧ (D.mem u).A.T ≠ D.host.g 1) : UnitaryVolumeMass.cIdFlag D X := by sorry
