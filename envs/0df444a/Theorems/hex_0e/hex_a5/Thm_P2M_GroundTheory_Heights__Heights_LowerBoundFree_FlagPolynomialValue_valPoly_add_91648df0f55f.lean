-- Prove2me | Theorems.hex_0e.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagPolynomialValue_valPoly_add_91648df0f55f
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagPolynomialValue_valPoly_add_91648df0f55f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:52:20.458804+00:00
-- url     : https://prove2.me/theorems/0ea5cfa1-af7e-443c-844d-34bbd59d0b6e
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Polynomial Value val Poly add 91648df0f55f: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Polynomial Value val Poly add 91648df0f5
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Polynomial Value val Poly add 91648df0f55f construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Polynomial Value val Poly add 91648df0f55f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagPolyValue.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagPolyValue.lean#L33-L36

import Mathlib
import Definitions.hex_dc.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineMore
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_dd.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagPolyValue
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo FlagModelAlt
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagPolynomialValue
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagPolynomialValue_valPoly_add_91648df0f55f {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ} {σ : Type} {P P' : MvPolynomial σ Ω}
    {Q Q' : MvPolynomial σ ℂ} (h : ValPoly y z P Q) (h' : ValPoly y z P' Q') :
    ValPoly y z (P + P') (Q + Q') := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagPolynomialValue».«valPoly_add» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagPolynomialValue_valPoly_add_91648df0f55f
