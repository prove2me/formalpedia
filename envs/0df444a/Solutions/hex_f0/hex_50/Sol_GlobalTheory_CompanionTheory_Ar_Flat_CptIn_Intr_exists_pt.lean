-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr.exists_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:52:46.803871+00:00
-- url     : https://prove2.me/submissions/250100b5-328e-4e24-a961-19ed1386ad74

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_fc.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormNotInCoordIdeal
import Theorems.hex_1c.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CptIn_Intr_germ_closedPoint
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CptIn GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr
theorem _root_.solution {U : X.Opens} (hU : IsAffineOpen U) (ε : Γ(X, U) →+* ℂ) :
    ∃ (z : Spec (CommRingCat.of ℂ) ⟶ X) (hz : z (IsLocalRing.closedPoint (CommRingCat.of ℂ)) ∈ U), ∀ s,
      (Scheme.stalkClosedPointTo z).hom (X.presheaf.germ U _ hz s) = ε s := by
  let z : Spec (CommRingCat.of ℂ) ⟶ X := Spec.map (CommRingCat.ofHom ε) ≫ hU.fromSpec
  have hz : z (IsLocalRing.closedPoint (CommRingCat.of ℂ)) ∈ U := by
    have : z (IsLocalRing.closedPoint (CommRingCat.of ℂ)) ∈ Set.range hU.fromSpec :=
      ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
    rwa [hU.range_fromSpec] at this
  refine ⟨z, hz, fun s => ?_⟩
  have hfs : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U := by rw [hU.fromSpec_preimage_self]
  have h1 : hU.fromSpec.appLE U ⊤ hfs = (Scheme.ΓSpecIso Γ(X, U)).inv := by
    rw [Scheme.Hom.appLE, IsAffineOpen.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    convert Category.comp_id _
    exact (Spec Γ(X, U)).presheaf.map_id _
  have h2 : z.appLE U ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem z hz).ge =
      hU.fromSpec.appLE U ⊤ hfs ≫ (Spec.map (CommRingCat.ofHom ε)).appTop := by
    have := Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom ε)) hU.fromSpec U ⊤ ⊤ hfs (fun _ _ => trivial)
    rw [Scheme.Hom.appTop]
    rw [← Scheme.Hom.appLE_eq_app (f := Spec.map (CommRingCat.ofHom ε)) (U := ⊤)]
    exact this.symm
  have key : X.presheaf.germ U _ hz ≫ Scheme.stalkClosedPointTo z = CommRingCat.ofHom ε := by
    rw [germ_closedPoint z U hz, h2, h1, Category.assoc, Scheme.ΓSpecIso_naturality]
    exact (Scheme.ΓSpecIso Γ(X, U)).inv_hom_id_assoc _
  exact congrArg (fun f => f.hom s) key
end GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr
