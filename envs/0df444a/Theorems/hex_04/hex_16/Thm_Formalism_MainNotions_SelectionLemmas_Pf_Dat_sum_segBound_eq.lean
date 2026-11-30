-- Prove2me | Theorems.hex_04.hex_16.Thm_Formalism_MainNotions_SelectionLemmas_Pf_Dat_sum_segBound_eq
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.Dat.sum_segBound_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:41:52.002223+00:00
-- url     : https://prove2.me/theorems/0416d7e5-5638-51de-bb42-4d37d74671a2
-- title:
--   Dat: sum seg Bound eq
-- statement:
--   The Dat construction uses the sum seg Bound eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FamilyDegreesAdmissible.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FamilyDegreesAdmissible.lean#L49-L52

import Definitions.hex_ce.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FactorialMulChooseEqProdRange
import Definitions.hex_5a.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FamilyDegreesAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
open Formalism.MainNotions.SelectionLemmas.Pf.Dat
variable {n' r : ℕ} [NeZero n'] (X : Dat n' r) (p K : ℕ)

theorem Formalism.MainNotions.SelectionLemmas.Pf.Dat.sum_segBound_eq (j : ℤ) (b : ℤ → ℕ) :
    X.segBound p K j b = (X.firstSumFactor * X.sumWf p K j * X.sumTf p K j) * ∏ x ∈ X.F.LLset j, sumBin r K (b x) := by sorry
