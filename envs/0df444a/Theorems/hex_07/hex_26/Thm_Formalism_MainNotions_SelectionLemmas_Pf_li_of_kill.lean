-- Prove2me | Theorems.hex_07.hex_26.Thm_Formalism_MainNotions_SelectionLemmas_Pf_li_of_kill
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.li_of_kill
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:47:35.488435+00:00
-- url     : https://prove2.me/theorems/0726e3e7-577e-51a9-a4f3-0e08468e7590
-- title:
--   Pf: li of kill
-- statement:
--   The Pf construction uses the li of kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ScaleSCoeffZero.lean#L63-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ScaleSCoeffZero.lean#L63-L103

import Definitions.hex_e5.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeight
import Definitions.hex_5a.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ScaleSCoeffZero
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
variable {R σ : Type} [CommRing R] (S : Set σ)

theorem Formalism.MainNotions.SelectionLemmas.Pf.li_of_kill {ι : Type} (m : ι → σ →₀ ℕ) (w : ι → MvPolynomial σ R)
    (h : LinearIndependent R fun q => monomial (m q) (1 : R) * kill S (w q)) :
    LinearIndependent R fun q => monomial (m q) (1 : R) * w q := by sorry
