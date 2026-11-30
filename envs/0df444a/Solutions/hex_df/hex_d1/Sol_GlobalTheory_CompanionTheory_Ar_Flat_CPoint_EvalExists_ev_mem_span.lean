-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists.ev_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:21:22.095602+00:00
-- url     : https://prove2.me/submissions/920f37f9-9d73-46af-a0f0-8e5339048d84

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_81.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeExtendScalars
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists
namespace GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists
theorem _root_.solution {Ω W J K C X A : Type} [Field Ω] [AddCommGroup W] [Module Ω W] [Fintype J]
    (R R' : Subring Ω) (hR : R ≤ R') (L : Submodule R' W) (u : J → L) (v : K → L)
    (huv : ∀ q, (v q : W) ∈ Submodule.span R (Set.range fun j => (u j : W)))
    [Field C] [AddCommGroup X] [Module C X] [CommRing A] [Algebra A C] [Module A X] [IsScalarTower A C X]
    (ψ : R' →+* C) (ev : L →ₛₗ[ψ] X) (hψ : ∀ r : R, ψ ⟨r, hR r.2⟩ ∈ (algebraMap A C).range) (q : K) :
    ev (v q) ∈ Submodule.span A (Set.range fun j => ev (u j)) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (huv q)
  have : v q = ∑ j, (⟨c j, hR (c j).2⟩ : R') • u j := by
    apply Subtype.ext
    rw [← hc]
    simp only [AddSubmonoidClass.coe_finset_sum, Submodule.coe_smul]
    rfl
  rw [this, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smulₛₗ]
  obtain ⟨a, ha⟩ := hψ (c j)
  rw [← ha, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
end GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists
