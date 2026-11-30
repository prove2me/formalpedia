-- Prove2me | Theorems.hex_17.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_GramAtPosDef_proof_bee482b7bbb2
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_GramAtPosDef_proof_bee482b7bbb2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:14:30.219909+00:00
-- url     : https://prove2.me/theorems/17cd9aa8-ab2c-539a-bfd3-418be133729a
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Gram At Pos Def proof bee482b7bbb2: P2 M Ground Theory Heights  Heights Lower Bound Free Gram At Pos Def proof bee482b7bbb2
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Gram At Pos Def proof bee482b7bbb2 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Gram At Pos Def proof bee482b7bbb2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/GramMatrices/PGramAtPosDef.lean#L18-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/GramMatrices/PGramAtPosDef.lean#L18-L62

import Mathlib
import Definitions.hex_28.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_GramMatrices_StatementsGramAtPosDef
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
import Definitions.hex_c2.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_GramMatrices_PGramAtPosDef
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae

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
open scoped Matrix ComplexOrder
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_GramAtPosDef_proof_bee482b7bbb2 (D : ComponentData II Ψ K ι Ω E) : GramAtPosDef.Statement D := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«GramAtPosDef».«proof» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_GramAtPosDef_proof_bee482b7bbb2
