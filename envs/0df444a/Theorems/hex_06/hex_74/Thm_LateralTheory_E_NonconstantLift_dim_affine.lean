-- Prove2me | Theorems.hex_06.hex_74.Thm_LateralTheory_E_NonconstantLift_dim_affine
-- name    : LateralTheory.E.NonconstantLift.dim_affine
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:05:17.800741+00:00
-- url     : https://prove2.me/theorems/0674c715-f0ad-5251-b304-485ae455ecd3
-- title:
--   Nonconstant Lift: dim affine
-- statement:
--   The Nonconstant Lift construction uses the dim affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLiftNonconstOf.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLiftNonconstOf.lean#L9-L13

import Definitions.hex_f7.hex_d3.Def_Development_EtaleCohomology_EtaleSheaves_QuotientFieldNonconstantLift
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_16.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LeafLiftNonconstOf
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.NonconstantLift

theorem LateralTheory.E.NonconstantLift.dim_affine {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) :
    ringKrullDim Γ(X, U) = topologicalKrullDim (U : Set X) := by sorry
