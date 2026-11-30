-- Prove2me | Theorems.hex_0d.hex_fe.Thm_Formalism_MainNotions_N_Ln34_GenPf_mem_or_inv_mem
-- name    : Formalism.MainNotions.N.Ln34.GenPf.mem_or_inv_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:38:55.861382+00:00
-- url     : https://prove2.me/theorems/0dfedcaa-ae5b-4914-ae5c-351d41de5bf5
-- title:
--   Gen Pf: mem or inv mem
-- statement:
--   The Gen Pf construction uses the mem or inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/GeneratorBoundOfHypotheses.lean#L11-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/GeneratorBoundOfHypotheses.lean#L11-L29

import Definitions.hex_3d.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalFormOfThreeInputs
import Definitions.hex_a3.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GeneratorBoundOfHypotheses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.GenPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.N.Ln34.GenPf.mem_or_inv_mem (P : LocPrime l) (LL : FinExt l) (x : ↥LL.1) :
    x ∈ OL LL ∨ x⁻¹ ∈ OL LL := by sorry
