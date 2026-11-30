-- Prove2me | Theorems.hex_25.hex_97.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_dvd_zeta
-- name    : Formalism.MainNotions.N.Ln34.LevelExpansions.dvd_zeta
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:22:28.748202+00:00
-- url     : https://prove2.me/theorems/2597f0e6-95ff-5947-9c7e-7489dbd52c13
-- title:
--   Level Expansions: dvd zeta
-- statement:
--   The Level Expansions construction uses the dvd zeta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ExpansionLowCoeffsIntegral.lean#L37-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ExpansionLowCoeffsIntegral.lean#L37-L46

import Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand
import Definitions.hex_76.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DescentValuation
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_d0.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ConstantCoeffQZeroEqP
import Definitions.hex_7e.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExpansionLowCoeffsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.DescentValuation PowerSeries

theorem Formalism.MainNotions.N.Ln34.LevelExpansions.dvd_zeta {O : Type*} [CommRing O] [IsDomain O] (p : ℕ) (hp : p.Prime) (z : O) (hz : z ^ p = 1)
    (hz1 : z ≠ 1) : (p : O) ∣ (z - 1) ^ (p - 1) := by sorry
