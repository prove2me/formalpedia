-- Prove2me | Theorems.hex_00.hex_ec.Thm_UpperTheory_map_center_envelopingProductGL_mem_capelliAlgebra
-- name    : UpperTheory.map_center_envelopingProductGL_mem_capelliAlgebra
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:10:36.659172+00:00
-- url     : https://prove2.me/theorems/00ec1e97-1f9c-5818-8703-b02658aa7f33
-- title:
--   Upper Theory: map center enveloping Product GL mem capelli Algebra
-- statement:
--   The Upper Theory construction uses the map center enveloping Product GL mem capelli Algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/MapCenterEnvelopingProductGLMemCapelliAlgebra.lean#L8-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/MapCenterEnvelopingProductGLMemCapelliAlgebra.lean#L8-L71

import Definitions.hex_3e.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_HasUnivOfStep
import Definitions.hex_bb.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CapelliAlgebraMapOfGlRelations
import Definitions.hex_8d.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_GlRelationsHasUniversalProperty
import Definitions.hex_4a.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MapCenterEnvelopingProductGLMemCapelliAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
attribute [local instance 100] LieRing.ofAssociativeRing
open UpperTheory.V.Af.CuspFin

theorem UpperTheory.map_center_envelopingProductGL_mem_capelliAlgebra :
    ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (ι : Type) [Fintype ι] (n : ℕ) (b : Module.Basis (ι × Fin n × Fin n) ℝ 𝔤), (∀ v i j k l, ⁅b (v, i, j), b (v, k, l)⁆ = (if j = k then b (v, i, l) else 0) - (if l = i then b (v, k, j) else 0)) → (∀ v v', v ≠ v' → ∀ i j k l, ⁅b (v, i, j), b (v', k, l)⁆ = 0) → ∀ (A : Type) [Ring A] [Algebra ℂ A] [Algebra ℝ A] [IsScalarTower ℝ ℂ A] (ψ : UniversalEnvelopingAlgebra ℝ 𝔤 →ₐ[ℝ] A), ∀ z ∈ Subalgebra.center ℝ (UniversalEnvelopingAlgebra ℝ 𝔤), ψ z ∈ UpperTheory.V.Af.CuspFin.capAlg fun v i j => ψ (UniversalEnvelopingAlgebra.ι ℝ (b (v, i, j))) := by sorry
