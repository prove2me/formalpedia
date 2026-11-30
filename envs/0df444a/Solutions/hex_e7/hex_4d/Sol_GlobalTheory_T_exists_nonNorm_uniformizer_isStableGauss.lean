-- Prove2me | solution 1 for GlobalTheory.T.exists_nonNorm_uniformizer_isStableGauss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:12:01.020229+00:00
-- url     : https://prove2.me/submissions/01814128-ee63-46f6-9410-e9033296df0d

import Mathlib
import Definitions.hex_7a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussAtUniformiser
import Mathlib
import Definitions.hex_6c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsStableGauss
import Definitions.hex_6f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussAtUniformiserStatement
import Theorems.hex_e1.hex_e3.Thm_GlobalTheory_JR_WeilQuad_NonNorm_gauss_at_uniformiser


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR GlobalTheory.JR.WeilQuad Matrix MeasureTheory Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E] [Unram F E] (A : Et F E) (ψ : AddChar F ℂ) (x : A.Kˣ) (μ : Measure A.L) (ω : A.K → ℂ), Hyp A ψ x μ ω → ∀ G₁ : ℂ, IsStableGauss A ψ x μ 1 G₁ → ∃ ϖ : A.Kˣ, (¬ ∃ y, A.NL y = ϖ) ∧ IsStableGauss A ψ x μ ϖ (-(G₁ * ((A.absK ϖ : ℂ))⁻¹)) := by
  first | exact @GlobalTheory.JR.WeilQuad.NonNorm.gauss_at_uniformiser | exact GlobalTheory.JR.WeilQuad.NonNorm.gauss_at_uniformiser | (intros; apply GlobalTheory.JR.WeilQuad.NonNorm.gauss_at_uniformiser <;> assumption)
end _root_.GlobalTheory.T
