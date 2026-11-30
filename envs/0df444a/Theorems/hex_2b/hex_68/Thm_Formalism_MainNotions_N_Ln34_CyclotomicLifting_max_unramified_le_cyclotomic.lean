-- Prove2me | Theorems.hex_2b.hex_68.Thm_Formalism_MainNotions_N_Ln34_CyclotomicLifting_max_unramified_le_cyclotomic
-- name    : Formalism.MainNotions.N.Ln34.CyclotomicLifting.max_unramified_le_cyclotomic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:55:51.536123+00:00
-- url     : https://prove2.me/theorems/2b681fc5-316e-53e8-a7c8-b51e147550f7
-- title:
--   Cyclotomic Lifting: max unramified le cyclotomic
-- statement:
--   The Cyclotomic Lifting construction uses the max unramified le cyclotomic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/LiftPfA.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/LiftPfA.lean#L38-L39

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

theorem Formalism.MainNotions.N.Ln34.CyclotomicLifting.max_unramified_le_cyclotomic (K : FinExt l) : K0 K ≤ K0 (cycL K) := by sorry
