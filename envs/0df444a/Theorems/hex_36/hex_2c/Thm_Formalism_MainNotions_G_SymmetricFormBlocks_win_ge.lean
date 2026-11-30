-- Prove2me | Theorems.hex_36.hex_2c.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_win_ge
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.win_ge
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:53:13.387735+00:00
-- url     : https://prove2.me/theorems/362c72e5-efc4-5086-8acf-e316934b14ee
-- title:
--   Symmetric Form Blocks: win ge
-- statement:
--   The Symmetric Form Blocks construction uses the win ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/CoarseCLower.lean#L130-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/CoarseCLower.lean#L130-L133

import Definitions.hex_3a.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_KappaZeroNonneg
import Definitions.hex_c0.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CoarseCLower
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
variable (hS : SegFacts C0 CE1 CE2 X)
include hS

theorem Formalism.MainNotions.G.SymmetricFormBlocks.win_ge (aTop : Fin X.s → ℕ) (hT : aTop ∈ Fintype.piFinset (fun _ : Fin X.s => X.winA)) (i : Fin X.s) :
    (X.L.a : ℝ) ≤ aTop i := by sorry
