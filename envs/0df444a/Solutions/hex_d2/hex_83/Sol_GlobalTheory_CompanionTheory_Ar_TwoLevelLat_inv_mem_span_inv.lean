-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TwoLevelLat.inv_mem_span_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:20:01.999414+00:00
-- url     : https://prove2.me/submissions/6135396d-27dd-437d-8022-9bc836f81639

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_83.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualRevDualRev
import Definitions.hex_16.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeFlagCmTypeDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Num.HodgeModel
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TwoLevelLat
noncomputable section
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.TwoLevelLat
theorem _root_.solution {R : Subring Ω} {a b : Ω} (hb : b ≠ 0)
    (h : Submodule.span R {a} = Submodule.span R {b}) : a⁻¹ ∈ Submodule.span R {b⁻¹} := by
  have hb' : b ∈ Submodule.span R {a} := by rw [h]; exact Submodule.mem_span_singleton_self b
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp hb'
  refine Submodule.mem_span_singleton.mpr ⟨u, ?_⟩
  rw [Subring.smul_def, smul_eq_mul] at hu ⊢
  have hu0 : (u : Ω) ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hu
    exact hb hu.symm
  rw [← hu, mul_inv, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
end GlobalTheory.CompanionTheory.Ar.TwoLevelLat
