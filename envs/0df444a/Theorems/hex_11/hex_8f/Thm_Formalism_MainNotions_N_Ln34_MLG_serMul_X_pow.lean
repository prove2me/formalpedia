-- Prove2me | Theorems.hex_11.hex_8f.Thm_Formalism_MainNotions_N_Ln34_MLG_serMul_X_pow
-- name    : Formalism.MainNotions.N.Ln34.MLG.serMul_X_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:50:29.207706+00:00
-- url     : https://prove2.me/theorems/118fad4f-a251-5622-8aea-b4c8a318a15e
-- title:
--   MLG: ser Mul X pow
-- statement:
--   The MLG construction uses the ser Mul X pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelLPfG.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelLPfG.lean#L59-L63

import Definitions.hex_02.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfF
import Definitions.hex_97.hex_7b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.MLG
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {LL V' : Type} [Field LL] [AddCommGroup V'] [Module LL V']

theorem Formalism.MainNotions.N.Ln34.MLG.serMul_X_pow (h : ℕ) (F : ℤ → V') (i : ℤ) :
    serMul (PowerSeries.X ^ h : PowerSeries LL) F i = F (i - h) := by sorry
