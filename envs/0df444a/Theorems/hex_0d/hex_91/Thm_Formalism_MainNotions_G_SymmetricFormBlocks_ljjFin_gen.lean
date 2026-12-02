-- Prove2me | Theorems.hex_0d.hex_91.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_ljjFin_gen
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.ljjFin_gen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:15:30.502652+00:00
-- url     : https://prove2.me/theorems/0d91523f-55e8-5320-bc90-255531626bb2
-- title:
--   Symmetric Form Blocks: ljj Fin gen
-- statement:
--   The Symmetric Form Blocks construction uses the ljj Fin gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestLjjFinProved.lean#L102-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestLjjFinProved.lean#L102-L106

import Definitions.hex_86.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BePhiAddLeft
import Definitions.hex_06.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FinrankLjjSpan
import Definitions.hex_68.hex_6f.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_TheoremM
import Definitions.hex_f4.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestLjjFinProved
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
variable {p : ℕ} [Fact p.Prime] {N r : ℕ} [NeZero r] (G : Formalism.GM.M.BlockData N)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.ljjFin_gen (j : Fin G.T.t → ℕ) (jp : ℕ) :
    (Ljj p (r := r) G j jp).FG ∧
    ∃ W : Submodule ℚ_[p] (MvPolynomial (Formalism.GM.M.BVar N r G.T.t) ℚ_[p]),
      FiniteDimensional ℚ_[p] W ∧ ∀ u ∈ Ljj p (r := r) G j jp, u ∈ W := by sorry
