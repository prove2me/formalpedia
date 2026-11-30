-- Prove2me | Theorems.hex_0a.hex_70.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MuLineNormEq_valAt_torusSmul_da3827081cb0
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_MuLineNormEq_valAt_torusSmul_da3827081cb0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:26:59.564895+00:00
-- url     : https://prove2.me/theorems/0a70f000-4dcf-510e-b858-1372e835f57d
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Mu Line Norm Eq val At torus Smul da3827081cb0: P2 M Ground Theory Heights  Heights Nine Statements Mu Line Norm Eq val At torus Smul da3827081cb0
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Mu Line Norm Eq val At torus Smul da3827081cb0 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Mu Line Norm Eq val At torus Smul da3827081cb0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PMuLineNormEq.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PMuLineNormEq.lean#L23-L28

import Mathlib
import Definitions.hex_4c.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_MuLineNormEq
import Definitions.hex_10.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_MuFrameNormIndep
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
import Definitions.hex_c2.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_GramMatrices_PGramAtPosDef
import Definitions.hex_a7.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuLineNormEq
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexOrder
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)]
open GroundTheory.Heights₂.Heights.NineStatements.MuLineNormEq
omit [Algebra ℚ Ω]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_MuLineNormEq_valAt_torusSmul_da3827081cb0 {y : (Σ k, ι k) → Ω} {w : (Σ k, ι k) → ℂ} (hw : w ∈ mcPts (mCoordIdeal y))
    {s : K → ℂ} (hs : ∀ k, s k ≠ 0) (hsw : torusSmul s w ∈ mcPts (mCoordIdeal y)) {a : Ω} {v : ℂ}
    (hv : IsValueAt y a w v) : valAt y a (torusSmul s w) = valAt y a w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«MuLineNormEq».«valAt_torusSmul» := P2M_GroundTheory_Heights__Heights_NineStatements_MuLineNormEq_valAt_torusSmul_da3827081cb0
