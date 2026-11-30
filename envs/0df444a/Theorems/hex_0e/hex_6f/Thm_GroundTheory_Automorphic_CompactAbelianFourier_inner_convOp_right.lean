-- Prove2me | Theorems.hex_0e.hex_6f.Thm_GroundTheory_Automorphic_CompactAbelianFourier_inner_convOp_right
-- name    : GroundTheory.Automorphic.CompactAbelianFourier.inner_convOp_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:49:27.188741+00:00
-- url     : https://prove2.me/theorems/0e6f8679-4f19-5df3-8bd8-63d7ef15d15c
-- title:
--   Compact Abelian Fourier: inner conv Op right
-- statement:
--   The Compact Abelian Fourier construction uses the inner conv Op right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactAbelianCharacters.lean#L202-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactAbelianCharacters.lean#L202-L210

import Mathlib
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_e9.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsCharNeOne
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open MeasureTheory Filter Topology Module End
open scoped InnerProductSpace ComplexConjugate ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.CompactAbelianFourier
noncomputable section
set_option linter.unusedSectionVars false
variable {C : Type*} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
  [T2Space C]
variable [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]
  (μ : Measure C) [μ.IsHaarMeasure]
variable (ψ : C(C, ℝ))

theorem GroundTheory.Automorphic.CompactAbelianFourier.inner_convOp_right (f g : Lp ℂ 2 μ) :
    ⟪f, convOp μ ψ g⟫_ℂ = ∫ y, ∫ x, (ψ (y / x) : ℂ) * (conj (f y) * g x) ∂μ ∂μ := by sorry
