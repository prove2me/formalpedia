-- Prove2me | solution 1 for GlobalTheory.Points.mem_range_comp_iff_of_isClosedImmersion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:19:08.651955+00:00
-- url     : https://prove2.me/submissions/e48427c7-98e9-4e10-8dd5-1c07d47bfdde

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Theorems.hex_d1.hex_10.Thm_GlobalTheory_Points_valR_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CommRingCat.HomTopology
variable {C : Type} [CommRing C] [TopologicalSpace C] {X Y : Scheme.{0}}
variable [IsTopologicalRing C]
variable [IsLocalRing C] [IsOpenUnits C]
omit [TopologicalSpace C] [IsTopologicalRing C] [IsLocalRing C] [IsOpenUnits C]
namespace GlobalTheory.Points
theorem _root_.solution (i : X ⟶ Y) [IsClosedImmersion i] {V : Y.Opens}
    (hV : IsAffineOpen V) (y : Sp C ⟶ Y) (hy : ⊤ ≤ y ⁻¹ᵁ V) :
    y ∈ Set.range (fun x : Sp C ⟶ X => x ≫ i) ↔ ∀ f, (i.app V).hom f = 0 → valR y V f = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ f hf
    rw [valR_comp, hf]
    exact valR_zero x _ hy
  · intro H
    have hk : RingHom.ker (i.app V).hom ≤ RingHom.ker (valMap y V hy).hom := fun f hf => by
      rw [RingHom.mem_ker, ← valR_eq]
      exact H f hf
    let ψ : Γ(X, i ⁻¹ᵁ V) →+* C := (i.app V).hom.liftOfSurjective (i.app_surjective V hV)
      ⟨(valMap y V hy).hom, hk⟩
    have hψ : i.appLE V (i ⁻¹ᵁ V) le_rfl ≫ CommRingCat.ofHom ψ = valMap y V hy := by
      rw [Scheme.Hom.appLE_eq_app]
      ext f
      exact RingHom.liftOfSurjective_comp_apply (i.app V).hom (i.app_surjective V hV)
        ⟨(valMap y V hy).hom, hk⟩ f
    refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ (hV.preimage i).fromSpec, ?_⟩
    show (Spec.map (CommRingCat.ofHom ψ) ≫ (hV.preimage i).fromSpec) ≫ i = y
    rw [Category.assoc, ← hV.SpecMap_appLE_fromSpec i (hV.preimage i) le_rfl, ← Category.assoc,
      ← Spec.map_comp, hψ, specMap_valMap_fromSpec]
end GlobalTheory.Points
