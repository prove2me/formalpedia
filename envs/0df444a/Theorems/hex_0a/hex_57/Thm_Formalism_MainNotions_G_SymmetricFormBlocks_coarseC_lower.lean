-- Prove2me | Theorems.hex_0a.hex_57.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_coarseC_lower
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.coarseC_lower
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:47:52.041143+00:00
-- url     : https://prove2.me/theorems/0a5702ec-0ba6-5b74-b0db-8c3448574778
-- title:
--   Symmetric Form Blocks: coarse C lower
-- statement:
--   The Symmetric Form Blocks construction uses the coarse C lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/CoarseCLower.lean#L103-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/CoarseCLower.lean#L103-L119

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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.coarseC_lower (aTop : Fin X.s → ℕ) (b : SegBlock X.s X.r) (hD : DigitsOK X.p (X.S C0 CE1 CE2) aTop b)
    (i : Fin X.s) :
    (aTop i : ℝ) - ((X.r : ℝ) + 1) * ((X.S C0 CE1 CE2).P X.p i : ℝ) ≤
      (coarseC X.p (X.S C0 CE1 CE2) aTop b i : ℝ) * ((X.S C0 CE1 CE2).P X.p i : ℝ) := by sorry
