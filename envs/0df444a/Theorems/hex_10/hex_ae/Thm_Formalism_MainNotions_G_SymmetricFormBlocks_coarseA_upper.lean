-- Prove2me | Theorems.hex_10.hex_ae.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_coarseA_upper
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.coarseA_upper
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:28:38.306275+00:00
-- url     : https://prove2.me/theorems/10aecf17-e2ee-4d55-b698-b459299e2a39
-- title:
--   Symmetric Form Blocks: coarse A upper
-- statement:
--   The Symmetric Form Blocks construction uses the coarse A upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/CoarseCLower.lean#L121-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/CoarseCLower.lean#L121-L128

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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.coarseA_upper (b : SegBlock X.s X.r) (i : Fin X.s) :
    (coarseA X.p (X.S C0 CE1 CE2) b i : ℝ) * ((X.S C0 CE1 CE2).P X.p i : ℝ) ≤ 5 / 2 * X.L.b' := by sorry
