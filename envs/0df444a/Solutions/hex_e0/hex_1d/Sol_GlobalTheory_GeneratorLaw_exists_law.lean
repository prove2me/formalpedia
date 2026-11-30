-- Prove2me | solution 1 for GlobalTheory.GeneratorLaw.exists_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:33:36.865629+00:00
-- url     : https://prove2.me/submissions/b992d590-edaa-4296-865e-e2567d7f1e03

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_15.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PrimitiveCocycle
import Definitions.hex_0d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GeneratorSchemeProperties
import Definitions.hex_f1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenAndBijectiveOfWeightUnits
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_35.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGrpObjSplitExtensionOfGenerators
import Theorems.hex_38.hex_50.Thm_GlobalTheory_GeneratorLaw_exists_grpObj
import Theorems.hex_e2.hex_2b.Thm_GlobalTheory_GeneratorLaw_pt_ext
import Theorems.hex_b0.hex_13.Thm_GlobalTheory_GeneratorLaw_exists_unit_pt
import Theorems.hex_62.hex_33.Thm_GlobalTheory_GeneratorLaw_exists_units
import Theorems.hex_52.hex_36.Thm_GlobalTheory_GeneratorLaw_exists_mul
import Theorems.hex_31.hex_1a.Thm_GlobalTheory_GeneratorLaw_exists_inv
import Theorems.hex_0b.hex_c4.Thm_GlobalTheory_GeneratorLaw_gm_char
import Theorems.hex_e2.hex_53.Thm_GlobalTheory_GeneratorLaw_hom_ext_basis
import Theorems.hex_5c.hex_ee.Thm_GlobalTheory_GeneratorLaw_constr_basis
import Theorems.hex_4a.hex_04.Thm_GlobalTheory_PrimCocycle_primitive_cocycle
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_bf.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isMonHom_of_mul
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GeneratorLaw
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] [IsCommMonObj B] {κ : Type} {O : κ → RigLB B} {G : Over S}
  {q : G ⟶ B} {u : ∀ k (i : (O k).L.ι), Γ(G.left, q.left ⁻¹ᵁ (O k).L.U i)ˣ}
namespace GlobalTheory.GeneratorLaw
theorem _root_.solution (hG : GlobalFnsSt) (hB : IsAbelianScheme B) (hp : ∀ k, ∃ t : LB.Gen (abelian₂ B (O k).L), t.IsGen)
    (hu : ∀ k, GenScheme.Compat (O k).L q.left (u k)) (hU : GenScheme.Univ (fun k => (O k).L) q.left u)
    {X : Type} [AddCommGroup X] (b : Module.Basis κ ℤ X) :
    ∃ _ : GrpObj G, IsCommMonObj G ∧ IsMonHom q ∧ nv O q u η[G] = 1 ∧ ∃ i : splitTorus S X ⟶ G, IsMonHom i ∧
      IsPullback i (toUnit _) q η[B] ∧ ∀ (W : Over S) (t : W ⟶ splitTorus S X) (g : W ⟶ G),
        ((t ≫ i) * g) ≫ q = g ≫ q ∧
        nv O q u ((t ≫ i) * g) = av O (fun k => charUnit S X (b k)) t * nv O q u g := by
  choose t ht hv using fun k => PrimCocycle.primitive_cocycle hG S B hB (O k) (hp k)
  have v₁ : ∀ {W : Over S} (x : W ⟶ B), vv t x 1 = 1 := fun x => funext₃ fun k z J => (hv k _ z J.1 J.2).1 x
  have v₂ : ∀ {W : Over S} (x y : W ⟶ B), vv t x y = vv t y x :=
    fun x y => funext₃ fun k z J => (hv k _ z J.1 J.2).2.1 x y
  obtain ⟨m, hm⟩ := exists_mul hu hU ht
  obtain ⟨j, hj⟩ := exists_inv hu hU ht
  obtain ⟨e, e₁, e₂⟩ := exists_unit_pt hU (Y := 𝟙_ _) 1
  have e₃ : ∀ W : Over S, nv O q u (toUnit W ≫ e) = 1 := fun W =>
    (e₂ W _).trans (funext₃ fun k z J => map_one _)
  obtain ⟨_, hc, rfl, rfl⟩ := exists_grpObj q (PV O) (nv O q u) (vv t) (pt_ext hu hU) v₁ v₂
    (fun x y w => funext₃ fun k z J => (hv k _ z J.1 J.2).2.2 x y w) m (fun x y => (hm _ x y).1)
    (fun x y => (hm _ x y).2) e (fun W => by rw [Category.assoc, e₁, MonObj.comp_one]) e₃
    j (fun x => (hj _ x).1) (fun x => (hj _ x).2)
  have m₁ : ∀ (W : Over S) (x y : W ⟶ G), (x * y) ≫ q = (x ≫ q) * (y ≫ q) := fun W x y => (hm W x y).1
  have m₂ : ∀ (W : Over S) (x y : W ⟶ G), nv O q u (x * y) =
      nv O q u x * nv O q u y * (vv t (x ≫ q) (y ≫ q))⁻¹ := fun W x y => (hm W x y).2
  obtain ⟨i, i₁, i₂⟩ := exists_unit_pt hU fun k => charUnit S X (b k)
  have i₃ : ∀ {W : Over S} (t : W ⟶ splitTorus S X), (t ≫ i) ≫ q = 1 := fun t => by
    rw [Category.assoc, i₁, MonObj.comp_one]
  have act : ∀ (W : Over S) (t : W ⟶ splitTorus S X) (g : W ⟶ G), ((t ≫ i) * g) ≫ q = g ≫ q ∧
      nv O q u ((t ≫ i) * g) = av O (fun k => charUnit S X (b k)) t * nv O q u g := fun W t g =>
    ⟨by rw [m₁, i₃, _root_.one_mul], by rw [m₂, i₃, v₂, v₁, i₂, inv_one, _root_.mul_one]⟩
  refine ⟨_, hc, isMonHom_of_mul q m₁, ?_, i, isMonHom_of_mul i fun W x y => ?_, ?_, act⟩
  · have := e₃ (𝟙_ _)
    rwa [toUnit_unit, Category.id_comp] at this
  · refine pt_ext hu hU _ _ (by rw [i₃, (act W x _).1, i₃]) ?_
    rw [(act W x _).2, i₂, i₂]
    refine funext₃ fun k z J => (gm_char _ _ _).trans ?_
    rw [map_mul, MonoidHom.mul_apply, map_mul, ← gm_char, ← gm_char]; rfl
  · have inj : ∀ {W : Over S} (x y : W ⟶ splitTorus S X), x ≫ i = y ≫ i → x = y := fun {W} x y h => by
      apply (splitTorusPointsEquiv S X W).injective
      refine hom_ext_basis b fun k => unit_ext fun z _ => ?_
      choose J hJ using fun χ : W.left ⟶ B.left => exists_chart (O k).isLB (χ z)
      rw [← gm_char, ← gm_char]
      exact congrFun (congrFun (congrFun ((i₂ W x).symm.trans ((congrArg _ h).trans (i₂ W y))) k) z) ⟨J, hJ⟩
    have ex : ∀ {W : Over S} (g : W ⟶ G), g ≫ q = 1 → ∃ x : W ⟶ splitTorus S X, x ≫ i = g := fun {W} g h => by
      obtain ⟨a, ha⟩ := exists_units hu g h
      refine ⟨(splitTorusPointsEquiv S X W).symm (AddMonoidHom.toMultiplicativeLeft
        (b.constr ℤ fun k => Additive.ofMul (a k)).toAddMonoidHom), pt_ext hu hU _ _ ((i₃ _).trans h.symm) ?_⟩
      rw [i₂, ha]
      refine funext₃ fun k z J => (gm_char _ _ _).trans ?_
      rw [MulEquiv.apply_symm_apply, constr_basis]; rfl
    have one : ∀ s : PullbackCone q η[B], s.fst ≫ q = 1 := fun s => by
      rw [s.condition, toUnit_unique s.snd (toUnit _), Hom.one_def]
    exact ⟨⟨i₁⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => (ex _ (one s)).choose) (fun s => (ex _ (one s)).choose_spec)
      (fun s => toUnit_unique _ _) fun s l h _ => inj _ _ (h.trans (ex _ (one s)).choose_spec.symm)⟩⟩
end GlobalTheory.GeneratorLaw
