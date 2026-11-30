-- Prove2me | solution 1 for GlobalTheory.SecRingIso.hom_ext_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:48:14.44411+00:00
-- url     : https://prove2.me/submissions/000abc6b-5e84-494f-9c7e-5a3eb17142ea

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Theorems.hex_fc.hex_bd.Thm_GlobalTheory_SecRingIso_gs_comp_fromSpec
import Theorems.hex_0b.hex_0b.Thm_GlobalTheory_SecRingIso_hom_ext_spec
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.SecRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm TopologicalSpace
variable {X X' Y Z : Scheme.{0}}
namespace GlobalTheory.SecRingIso
theorem _root_.solution {U : X.Opens} (hU : IsAffineOpen U) {φ ψ : Z ⟶ X} (hφ : ∀ z, φ z ∈ U) (hψ : ∀ z, ψ z ∈ U)
    (h : ∀ (f : Γ(X, U)) (z : Z), gs φ z U f = gs ψ z U f) : φ = ψ := by
  have l : ∀ χ : Z ⟶ X, (∀ z, χ z ∈ U) → ∃ r : Z ⟶ Spec Γ(X, U), r ≫ hU.fromSpec = χ := fun χ hχ =>
    ⟨IsOpenImmersion.lift hU.fromSpec χ (by
      rw [hU.range_fromSpec]; rintro _ ⟨z, rfl⟩; exact hχ z), IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨p, rfl⟩ := l φ hφ
  obtain ⟨q, rfl⟩ := l ψ hψ
  rw [hom_ext_spec (p := p) (q := q) fun a z =>
    (gs_comp_fromSpec hU p z a).symm.trans ((h a z).trans (gs_comp_fromSpec hU q z a))]
end GlobalTheory.SecRingIso
