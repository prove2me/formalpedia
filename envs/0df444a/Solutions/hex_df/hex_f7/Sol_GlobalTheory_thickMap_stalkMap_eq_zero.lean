-- Prove2me | solution 1 for GlobalTheory.thickMap_stalkMap_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:43:40.823358+00:00
-- url     : https://prove2.me/submissions/461abf31-f752-4e67-b84a-53f151355f61

import Mathlib
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_aa.hex_55.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtOfSucc
import Definitions.hex_9c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSecIsMul
import Definitions.hex_9b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CstDvdOfCstMulEqZero
import Theorems.hex_fb.hex_24.Thm_GlobalTheory_cst_dvd_of_cst_mul_eq_zero
import Theorems.hex_d6.hex_a5.Thm_GlobalTheory_thickMap_comp_fGl
import Theorems.hex_bf.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
private theorem stalkMap_cst_eq_cst_comp {V : Type} [CommRing V] {Y Z : Scheme.{0}} (τ : Z ⟶ Y) (q : Y ⟶ Sp V) (z : Z)
    (a : V) : (τ.stalkMap z).hom (cst q (τ z) a) = cst (τ ≫ q) z a := by
  unfold cst
  have e1 : gs q (τ z) ⊤ ((Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom a) =
      gs (𝟙 Y) (τ z) (q ⁻¹ᵁ ⊤) ((q.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom a)) := by
    rw [gs_pull (𝟙 Y) q (τ z) ⊤ (by simp) _, Category.id_comp]
  rw [e1, ← gs_stalkMap τ z (q ⁻¹ᵁ ⊤) (by simp), gs_pull τ q z ⊤ (by simp)]
private theorem cst_comp_specMap_eq_cst_apply {V Q : Type} [CommRing V] [CommRing Q] (π : V →+* Q) {Z : Scheme.{0}}
    (q : Z ⟶ Sp Q) (z : Z) (a : V) :
    cst (q ≫ Spec.map (CommRingCat.ofHom π)) z a = cst q z (π a) := by
  have e := congrArg (fun g => g.hom a) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom π))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at e
  unfold cst
  rw [e]
  exact (gs_pull q _ z ⊤ (by simp) _).symm
private theorem cst_zero_rings_of_integers {V : Type} [CommRing V] {Z : Scheme.{0}} (q : Z ⟶ Sp V) (z : Z) : cst q z 0 = 0 := by
  unfold cst
  rw [map_zero]
  exact gs_zero q z ⊤ (by simp)
section
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
end
end GlobalTheory
end
end

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
    (hϖ : Irreducible ϖ) (G : Over (Spec (CommRingCat.of V))) [Flat G.hom] (e : ℕ)
    (y : (thickObj V (maximalIdeal V) e G).left)
    {t : (thickObj V (maximalIdeal V) (e + 1) G).left.presheaf.stalk (thickMap V (maximalIdeal V) e G y)}
    (ht : cst (fGl (maximalIdeal V) G (e + 1) ≫ G.hom) _ ϖ * t = 0) :
    ((thickMap V (maximalIdeal V) e G).stalkMap y).hom t = 0 := by
  classical
  have hm : maximalIdeal V = Ideal.span {ϖ} := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hc : fGl (maximalIdeal V) G (e + 1) ≫ G.hom =
      pullback.snd G.hom (thick V (maximalIdeal V) (e + 1)) ≫ thick V (maximalIdeal V) (e + 1) :=
    pullback.condition
  have hc0 : fGl (maximalIdeal V) G e ≫ G.hom =
      pullback.snd G.hom (thick V (maximalIdeal V) e) ≫ thick V (maximalIdeal V) e :=
    pullback.condition
  have e3 : cst (fGl (maximalIdeal V) G (e + 1) ≫ G.hom) (thickMap V (maximalIdeal V) e G y) ϖ =
      cst (pullback.snd G.hom (thick V (maximalIdeal V) (e + 1))) (thickMap V (maximalIdeal V) e G y)
        (Ideal.Quotient.mk (maximalIdeal V ^ (e + 1 + 1)) ϖ) := by
    rw [hc]; exact cst_comp_specMap_eq_cst_apply _ _ _ _
  rw [e3] at ht
  have hab : ∀ c : V ⧸ maximalIdeal V ^ (e + 1 + 1),
      Ideal.Quotient.mk (maximalIdeal V ^ (e + 1 + 1)) ϖ * c = 0 →
        Ideal.Quotient.mk (maximalIdeal V ^ (e + 1 + 1)) (ϖ ^ (e + 1)) ∣ c := by
    intro c hc1
    obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, hm, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hc1
    obtain ⟨d, hd⟩ := hc1
    have h2 : ϖ * c' = ϖ * (ϖ ^ (e + 1) * d) := by rw [hd, pow_succ', _root_.mul_assoc]
    refine ⟨Ideal.Quotient.mk _ d, ?_⟩
    rw [mul_left_cancel₀ hϖ.ne_zero h2, map_mul]
  obtain ⟨u, rfl⟩ := cst_dvd_of_cst_mul_eq_zero _ _ hab ht
  rw [map_mul]
  have e4 : ((thickMap V (maximalIdeal V) e G).stalkMap y).hom (cst (pullback.snd G.hom (thick V (maximalIdeal V) (e + 1))) (thickMap V (maximalIdeal V) e G y)
        (Ideal.Quotient.mk (maximalIdeal V ^ (e + 1 + 1)) (ϖ ^ (e + 1)))) = 0 := by
    rw [stalkMap_cst_eq_cst_comp]
    have e5 : cst (thickMap V (maximalIdeal V) e G ≫ pullback.snd G.hom (thick V (maximalIdeal V) (e + 1))) y
        (Ideal.Quotient.mk (maximalIdeal V ^ (e + 1 + 1)) (ϖ ^ (e + 1))) =
        cst ((thickMap V (maximalIdeal V) e G ≫ pullback.snd G.hom (thick V (maximalIdeal V) (e + 1))) ≫ thick V (maximalIdeal V) (e + 1)) y
          (ϖ ^ (e + 1)) := (cst_comp_specMap_eq_cst_apply _ _ _ _).symm
    have e6 : cst (pullback.snd G.hom (thick V (maximalIdeal V) e) ≫ thick V (maximalIdeal V) e) y (ϖ ^ (e + 1)) =
        cst (pullback.snd G.hom (thick V (maximalIdeal V) e)) y
          (Ideal.Quotient.mk (maximalIdeal V ^ (e + 1)) (ϖ ^ (e + 1))) := cst_comp_specMap_eq_cst_apply _ _ _ _
    have hmem : ϖ ^ (e + 1) ∈ maximalIdeal V ^ (e + 1) :=
      Ideal.pow_mem_pow ((IsLocalRing.mem_maximalIdeal _).mpr hϖ.not_isUnit) _
    rw [e5, Category.assoc, ← hc, ← Category.assoc, thickMap_comp_fGl, hc0, e6,
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem, cst_zero_rings_of_integers]
  rw [e4, zero_mul]
end GlobalTheory
