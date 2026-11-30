-- Prove2me | Theorems.hex_21.hex_e5.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_rank_eq_prod_choose
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.T.rank_eq_prod_choose
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:42:22.729993+00:00
-- url     : https://prove2.me/theorems/21e583d7-5ba0-53c6-bc36-f0000b9dbb70
-- title:
--   T: rank eq prod choose
-- statement:
--   The T construction uses the rank eq prod choose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ProdIccOneEqProdRange.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ProdIccOneEqProdRange.lean#L61-L69

import Definitions.hex_9a.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CountFromEqFilterLength
import Definitions.hex_70.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ProdIccOneEqProdRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
open Formalism.InvariantFactorPaths
variable {N r K : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.T.rank_eq_prod_choose (LL : Letters (Fin N)) (B : Fin N → ℕ) (n0 : ℕ) (hn : n0 ≤ N) :
    ∏ i ∈ Finset.Icc 1 n0, ((toL r K LL B).B i + (r + K) - 1).choose (r + K - 1) = rkA r K n0 B := by sorry
