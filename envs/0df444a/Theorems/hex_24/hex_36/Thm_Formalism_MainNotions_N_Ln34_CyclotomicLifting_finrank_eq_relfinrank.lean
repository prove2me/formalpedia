-- Prove2me | Theorems.hex_24.hex_36.Thm_Formalism_MainNotions_N_Ln34_CyclotomicLifting_finrank_eq_relfinrank
-- name    : Formalism.MainNotions.N.Ln34.CyclotomicLifting.finrank_eq_relfinrank
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:29:57.582418+00:00
-- url     : https://prove2.me/theorems/24369638-e031-5c46-bd52-78a62eb936e9
-- title:
--   Cyclotomic Lifting: finrank eq relfinrank
-- statement:
--   The Cyclotomic Lifting construction uses the finrank eq relfinrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/LiftPfA.lean#L65-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/LiftPfA.lean#L65-L75

import Definitions.hex_3d.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalFormOfThreeInputs
import Definitions.hex_dd.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_ce.hex_87.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LiftPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.CyclotomicLifting
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.N.Ln34.CyclotomicLifting.finrank_eq_relfinrank (K : FinExt l) :
    finrank ↥(K0 K) ↥K.1 = (K0 K).relfinrank K.1 := by sorry
