-- Prove2me | Theorems.hex_25.hex_07.Thm_Formalism_MainNotions_SelectionLemmas_Pf_eq_of_colH
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.eq_of_colH
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:45:33.995544+00:00
-- url     : https://prove2.me/theorems/250748e3-5657-5456-90cc-16b85a50c4a3
-- title:
--   Pf: eq of col H
-- statement:
--   The Pf construction uses the eq of col H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/CardIcutFilter.lean#L132-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/CardIcutFilter.lean#L132-L137

import Definitions.hex_b7.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_MemColRangeOfLeEntry
import Definitions.hex_1a.hex_53.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LeIffLtColH
import Definitions.hex_b0.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CardIcutFilter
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
variable {N r : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.eq_of_colH {μ μ' : Fin r → ℤ} (hμ : Antitone μ) (hμ' : Antitone μ') (h : ∀ c, colH μ c = colH μ' c) :
    μ = μ' := by sorry
