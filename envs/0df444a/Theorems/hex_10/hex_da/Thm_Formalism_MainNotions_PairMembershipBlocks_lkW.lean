-- Prove2me | Theorems.hex_10.hex_da.Thm_Formalism_MainNotions_PairMembershipBlocks_lkW
-- name    : Formalism.MainNotions.PairMembershipBlocks.lkW
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T09:43:04.128092+00:00
-- url     : https://prove2.me/theorems/10daa35d-3328-53ed-b24f-927559d9c8fa
-- title:
--   Pair Membership Blocks: lk W
-- statement:
--   The Pair Membership Blocks construction uses the lk W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/SumFiberMultideg.lean#L31-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/SumFiberMultideg.lean#L31-L46

import Definitions.hex_4e.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestPlOf
import Definitions.hex_57.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_SumFiberMultideg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.MainNotions.TestSideWords.TwistedFiltration.G3

theorem Formalism.MainNotions.PairMembershipBlocks.lkW {n' r : ℕ} (Fr : Frames n' r) (jz : ℤ) (μ : ℤ × Fin r →₀ ℕ) :
    wDeg (wSet Fr jz) μ ≤ ∑ m' : Fin r, multideg μ (Fr.fr (jz - 1) (r - 1 - m'.val)) := by sorry
