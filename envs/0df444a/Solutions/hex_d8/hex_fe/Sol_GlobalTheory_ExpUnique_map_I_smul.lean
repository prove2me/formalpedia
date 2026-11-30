-- Prove2me | solution 1 for GlobalTheory.ExpUnique.map_I_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:30:32.891635+00:00
-- url     : https://prove2.me/submissions/bba073ce-735f-4ebe-bcac-40273243261c

import Mathlib
import Definitions.hex_b4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueRealLinearOfEventuallyAddModDiscrete
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsInvariantNatLengthLattice
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_84.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ObjMapUniqueOfIsDominant
import Definitions.hex_1c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExpEqOfPeriodsOfMarking
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set
open GlobalTheory GlobalTheory.ExpUnique
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
namespace GlobalTheory.ExpUnique
theorem _root_.solution {g : ℕ} {X : Scheme.{0}} {e e' : (Fin g → ℂ) → (Sp ℂ ⟶ X)} (he : IsHolTo Set.univ e)
    (he' : IsHolTo Set.univ e') {v : Sp (DualNumber ℂ) ⟶ X} (hv : IsDerivAt0 e 0 v)
    (hu : ∀ w, IsDerivAt0 e w v → w = 0) (h : (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)) (hh : ∀ z, e (h z) = e' z)
    (z : Fin g → ℂ) : h (Complex.I • z) = Complex.I • h z := by
  refine sub_eq_zero.1 (hu _ ⟨hv.1, fun U hU f => (hv.2 U hU f).trans ?_⟩)
  have hx : ⊤ ≤ e 0 ⁻¹ᵁ U := by
    rw [← hv.1, Scheme.Hom.comp_preimage]
    exact fun p _ => hU trivial
  have h0 : e' 0 = e 0 := by rw [← hh, map_zero]
  have d1 := ((he U f).2.differentiableAt ((he U f).1.mem_nhds ⟨trivial, hx⟩)).hasFDerivAt
  have d2 := ((he' U f).2.differentiableAt ((he' U f).1.mem_nhds ⟨trivial, h0 ▸ hx⟩)).hasFDerivAt
  have d3 := HasFDerivAt.comp 0 (f := h) (by rw [map_zero]; exact d1.restrictScalars ℝ) h.hasFDerivAt
  have d4 := (d2.restrictScalars ℝ).unique (by
    convert d3 using 1
    ext z
    show _ = valAt' (e (h z)) U f
    rw [hh])
  have d5 : ∀ w, fderiv ℂ (fun b => valAt' (e' b) U f) 0 w = fderiv ℂ (fun b => valAt' (e b) U f) 0 (h w) :=
    fun w => DFunLike.congr_fun d4 w
  rw [map_zero, map_sub, ← d5, map_smul, map_smul, d5, sub_self]
end GlobalTheory.ExpUnique
