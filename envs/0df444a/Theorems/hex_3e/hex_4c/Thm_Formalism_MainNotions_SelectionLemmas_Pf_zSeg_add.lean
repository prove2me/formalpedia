-- Prove2me | Theorems.hex_3e.hex_4c.Thm_Formalism_MainNotions_SelectionLemmas_Pf_zSeg_add
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.zSeg_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:49:03.169127+00:00
-- url     : https://prove2.me/theorems/3e4cef4e-8a6d-4e58-ad08-1d0b5573d992
-- title:
--   Pf: z Seg add
-- statement:
--   The Pf construction uses the z Seg add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SegmentReductionOfColumnWords.lean#L133-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SegmentReductionOfColumnWords.lean#L133-L136

import Definitions.hex_c3.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantNeZeroOfResidueNeZero
import Definitions.hex_36.hex_25.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SegmentReductionOfColumnWords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace

theorem Formalism.MainNotions.SelectionLemmas.Pf.zSeg_add {n' r : ℕ} [NeZero n'] (X : Dat n' r) (p K : ℕ) (O : Type) [CommRing O] (j : ℤ)
    (y1 y2 : SegRing O r K) (e : ℤ × Fin (r + K) →₀ ℕ) :
    X.zSeg p K O j (y1 + y2) e = X.zSeg p K O j y1 e + X.zSeg p K O j y2 e := by sorry
