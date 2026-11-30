-- Prove2me | Theorems.hex_0e.hex_85.Thm_Formalism_MainNotions_N_Ln03_caseA_richLL
-- name    : Formalism.MainNotions.N.Ln03.caseA_richLL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:32:08.979125+00:00
-- url     : https://prove2.me/theorems/0e85cd49-579e-57b4-bca3-36e57952a9b5
-- title:
--   Ln03: case A rich LL
-- statement:
--   The Ln03 construction uses the case A rich LL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalCorollaryOfDeRham.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalCorollaryOfDeRham.lean#L34-L38

import Definitions.hex_6b.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoremOfUnramifiedLifting
import Definitions.hex_e1.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalCorollaryOfDeRham
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Module
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.N.Ln03.caseA_richLL (K LL : FinExt l) (m : ℕ) (hK : K.1 ≤ MaximalUnramifiedExtension l) (h2 : l ≠ 2) :
    CaseA K (richLL K LL m) := by sorry
