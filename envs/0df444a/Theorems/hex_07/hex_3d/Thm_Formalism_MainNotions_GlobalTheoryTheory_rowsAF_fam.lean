-- Prove2me | Theorems.hex_07.hex_3d.Thm_Formalism_MainNotions_GlobalTheoryTheory_rowsAF_fam
-- name    : Formalism.MainNotions.GlobalTheoryTheory.rowsAF_fam
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:45:12.86421+00:00
-- url     : https://prove2.me/theorems/073d9fa0-3f44-558a-87b6-a59b566fbcd3
-- title:
--   Global Theory Theory: rows AF fam
-- statement:
--   The Global Theory Theory construction uses the rows AF fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/FamilyPartFiveOfExplicitConstants.lean#L480-L481
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/FamilyPartFiveOfExplicitConstants.lean#L480-L481

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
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

theorem Formalism.MainNotions.GlobalTheoryTheory.rowsAF_fam {eps : ℝ} (Fm : FamP eps) : StandardLattice.RowsAF Fm := by sorry
