-- Prove2me | Theorems.hex_2c.hex_23.Thm_Formalism_MainNotions_SelectionLemmas_Pf_scaleS_monomial
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.scaleS_monomial
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:46:18.513946+00:00
-- url     : https://prove2.me/theorems/2c235afc-38ef-5dd3-ae05-4ec80e3b3470
-- title:
--   Pf: scale S monomial
-- statement:
--   The Pf construction uses the scale S monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ScaleSCoeffZero.lean#L29-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ScaleSCoeffZero.lean#L29-L49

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

theorem Formalism.MainNotions.SelectionLemmas.Pf.scaleS_monomial (m : σ →₀ ℕ) :
    scaleS (R := R) S (monomial m 1) = Polynomial.C (monomial m 1) * Polynomial.X ^ offDeg S m := by sorry
