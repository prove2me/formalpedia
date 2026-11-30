-- Prove2me | Theorems.hex_40.hex_ed.Thm_Formalism_MainNotions_SelectionLemmas_Pf_ell_split
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.ell_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:45:31.313631+00:00
-- url     : https://prove2.me/theorems/40ed7a6e-bf4f-5f28-87e1-beada34ed86a
-- title:
--   Pf: ell split
-- statement:
--   The Pf construction uses the ell split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FrobeniusReductionProduct.lean#L45-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FrobeniusReductionProduct.lean#L45-L59

import Definitions.hex_c5.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ColumnWordReductionOfFour
import Definitions.hex_c6.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrobeniusReductionProduct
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

theorem Formalism.MainNotions.SelectionLemmas.Pf.ell_split {n' r : ℕ} [NeZero n'] (X : Dat n' r) (p K : ℕ) (R : Type) [CommRing R] (j : ℤ)
    (e : ℤ × Fin (r + K) →₀ ℕ) (he : X.IsEll p K j e) :
    (monomial e 1 : SegRing R r K) = plEmb R r K (X.ellP K R j e) * nmEmb R r K (X.ellN K R j e) := by sorry
