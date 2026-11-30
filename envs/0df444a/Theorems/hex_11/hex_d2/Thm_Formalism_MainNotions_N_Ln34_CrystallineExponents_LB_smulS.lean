-- Prove2me | Theorems.hex_11.hex_d2.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_LB_smulS
-- name    : Formalism.MainNotions.N.Ln34.CrystallineExponents.LB_smulS
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:57:22.147583+00:00
-- url     : https://prove2.me/theorems/11d2485c-1c09-4246-92c6-bc80427ecc3d
-- title:
--   Crystalline Exponents: LB smul S
-- statement:
--   The Crystalline Exponents construction uses the LB smul S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ExistsInfFilVEqBot.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ExistsInfFilVEqBot.lean#L34-L37

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_34.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExistsInfFilVEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.CrystallineExponents
open Module
variable {LL : Type} [Field LL] {V : Type} [AddCommGroup V] [Module LL V]

theorem Formalism.MainNotions.N.Ln34.CrystallineExponents.LB_smulS {m : ℤ} {f : ℤ → V} (hf : LB m f) (g : PowerSeries LL) : LB m (smulS g f) := by sorry
