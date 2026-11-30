-- Prove2me | Theorems.hex_01.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_prod_X_pow_eq_monomial_0ac82a88c461
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_prod_X_pow_eq_monomial_0ac82a88c461
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:28:27.64001+00:00
-- url     : https://prove2.me/theorems/01f423ba-990a-5b6e-9872-90b9089df029
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Pos prod X pow eq monomial 0ac82a88c461: P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Pos prod X pow eq monomial 0a
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Pos prod X pow eq monomial 0ac82a88c461 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Pos prod X pow eq monomial 0ac82a88c461 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorPos.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorPos.lean#L54-L57

import Mathlib
import Definitions.hex_1d.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorPos
import Definitions.hex_16.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenFibreHomog
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorPos
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_prod_X_pow_eq_monomial_0ac82a88c461 (d : K → ℕ) {R : Type} [CommRing R] :
    (∏ k, (X k : MvPolynomial K R) ^ d k) = monomial (Finsupp.equivFunOnFinite.symm d) 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«VertFactorPos».«prod_X_pow_eq_monomial» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_prod_X_pow_eq_monomial_0ac82a88c461
