-- Prove2me | solution 1 for GlobalTheory.FracBd.mem_closure_of_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:09:23.325706+00:00
-- url     : https://prove2.me/submissions/ff69125b-7abd-471a-895c-b60e74c7b0cf

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_ce.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficientsStatement
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVectorStatement
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_a4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitJPolynomialBoundedDenominators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups UpperHalfPlane
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois GlobalTheory.Sieg
open GlobalTheory GlobalTheory.FracBd
open GlobalTheory.QFam
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]
namespace GlobalTheory.FracBd
theorem _root_.solution (ε : Ω →+* ℂ) {ζ x : Ω} (h : ε x ∈ Subring.closure {ε ζ}) : x ∈ Subring.closure {ζ} := by
  rw [← Set.image_singleton, ← RingHom.map_closure] at h
  obtain ⟨y, hy, hyx⟩ := Subring.mem_map.1 h
  rwa [← ε.injective hyx]
end GlobalTheory.FracBd
