-- Prove2me | solution 1 for GlobalTheory.cst_dvd_of_cst_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:26:40.191331+00:00
-- url     : https://prove2.me/submissions/c4a85ae4-2067-4e63-bf87-226c97a637e5

import Mathlib
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_aa.hex_55.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtOfSucc
import Definitions.hex_9c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSecIsMul
import Definitions.hex_9b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CstDvdOfCstMulEqZero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {S : Type} [CommRing S] {X : Scheme.{0}} (p : X ⟶ Sp S) [Flat p] (x : X) {a b : S}
    (hab : ∀ c, a * c = 0 → b ∣ c) {t : X.presheaf.stalk x} (ht : cst p x a * t = 0) : cst p x b ∣ t := by
  classical
  let ψ : S →+* (Spec (CommRingCat.of S)).presheaf.stalk (p x) :=
    ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ (Spec (CommRingCat.of S)).presheaf.germ ⊤ (p x) trivial).hom
  have hψ : ψ.Flat := by
    have e := Spec.algebraMap_stalkIso_inv (R := CommRingCat.of S) (p x)
    rw [show ψ = _ from congrArg CommRingCat.Hom.hom e.symm, CommRingCat.hom_comp, CommRingCat.hom_ofHom]
    refine RingHom.Flat.comp ?_ ?_
    · exact RingHom.flat_algebraMap_iff.mpr inferInstance
    · exact RingHom.Flat.of_bijective
        (Spec.stalkIso (CommRingCat.of S) (p x)).symm.commRingCatIsoToRingEquiv.bijective
  let φ : S →+* X.presheaf.stalk x := (p.stalkMap x).hom.comp ψ
  have hφ : ∀ c, cst p x c = φ c := by
    intro c
    simp only [φ, ψ, RingHom.comp_apply, CommRingCat.hom_comp]
    unfold cst
    rw [gs_eq p x ⊤ trivial]
    exact (Scheme.Hom.germ_stalkMap_apply (f := p) ⊤ x trivial _).symm
  have hfl : φ.Flat := RingHom.Flat.comp hψ (AlgebraicGeometry.Flat.stalkMap p x)
  let _ : Algebra S (X.presheaf.stalk x) := φ.toAlgebra
  have : Module.Flat S (X.presheaf.stalk x) := hfl
  rw [hφ] at ht
  rw [hφ]
  have h0 : ∑ _i : Unit, a • t = 0 := by
    simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using ht
  obtain ⟨k, c, y, hy, hc⟩ :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := fun _ : Unit => a) (x := fun _ => t) h0
  have hd : ∀ j, b ∣ c () j := fun j => hab _ (by simpa using hc j)
  choose d hd using hd
  refine ⟨∑ j, φ (d j) * y j, ?_⟩
  have hy' : t = ∑ j, c () j • y j := hy ()
  rw [hy', Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hd j, Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul, _root_.mul_assoc]
end GlobalTheory
