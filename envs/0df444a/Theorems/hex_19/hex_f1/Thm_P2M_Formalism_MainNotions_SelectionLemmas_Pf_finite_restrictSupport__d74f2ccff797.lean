-- Prove2me | Theorems.hex_19.hex_f1.Thm_P2M_Formalism_MainNotions_SelectionLemmas_Pf_finite_restrictSupport__d74f2ccff797
-- name    : P2M_Formalism_MainNotions_SelectionLemmas_Pf_finite_restrictSupport__d74f2ccff797
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:04:42.443525+00:00
-- url     : https://prove2.me/theorems/19f17ad1-ad4f-55ef-b27d-524083545bef
-- title:
--   P2 M Formalism Main Notions Selection Lemmas Pf finite restrict Support  d74f2ccff797: P2 M Formalism Main Notions Selection Lemmas Pf finite restrict Support  d74f2ccff797
-- statement:
--   The P2 M Formalism Main Notions Selection Lemmas Pf finite restrict Support  d74f2ccff797 construction uses the P2 M Formalism Main Notions Selection Lemmas Pf finite restrict Support  d74f2ccff797 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FiniteRestrictSupport.lean#L11-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FiniteRestrictSupport.lean#L11-L32

import Definitions.hex_e5.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeight
import Definitions.hex_2e.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FiniteRestrictSupport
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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas

theorem P2M_Formalism_MainNotions_SelectionLemmas_Pf_finite_restrictSupport__d74f2ccff797 (R : Type) [CommRing R] (σ : Type) (s : Set (σ →₀ ℕ)) (hs : s.Finite) :
    (restrictSupport R s : Submodule R (MvPolynomial σ R)).FG := by sorry

alias «Formalism».«MainNotions».«SelectionLemmas».«Pf».«finite_restrictSupport'» := P2M_Formalism_MainNotions_SelectionLemmas_Pf_finite_restrictSupport__d74f2ccff797
