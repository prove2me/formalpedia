-- Prove2me | solution 1 for GlobalTheory.T.exists_abelian_part_extension
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:19:13.678016+00:00
-- url     : https://prove2.me/submissions/d79be74f-fd20-4a34-906d-191dbfcfdb1a

import Mathlib
import Definitions.hex_8b.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsAbelianPartExtension
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_42.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsAbelianPartExtensionStatement
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Theorems.hex_af.hex_5a.Thm_GlobalTheory_CechPic_cls_cube_three
import Theorems.hex_30.hex_e9.Thm_GlobalTheory_CechPic_cls_cube_two
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_24.hex_ed.Thm_GlobalTheory_CechPic_lam_one_left
import Theorems.hex_7c.hex_8f.Thm_GlobalTheory_CechPic_lam_one_right
import Theorems.hex_a5.hex_5d.Thm_GlobalTheory_CechPic_lam_pull
import Theorems.hex_4c.hex_95.Thm_GlobalTheory_CechPic_pull_lam
import Theorems.hex_e2.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_AbB_adj_quot
import Theorems.hex_f8.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_AbB_exists_act
import Theorems.hex_b0.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_AbB_exists_bundle
import Theorems.hex_f5.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_AbB_geomConnected_tensor
import Theorems.hex_c6.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_AbB_smooth_tensor
import Theorems.hex_8c.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_AbB_vanish
import Theorems.hex_91.hex_3f.Thm_GlobalTheory_PrimNorm_exists_primitive_normalisation
import Theorems.hex_4e.hex_de.Thm_GlobalTheory_T_exists_torus_extension_finite
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_b0.hex_27.Thm_GlobalTheory_isSemiAbelian_of_isAbelianScheme
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_bc.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Out_proved_CubePullSt
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
import Theorems.hex_7b.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_triv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.CechPic
variable {X Y Z : Scheme.{0}}
end GlobalTheory.CechPic
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.CechPic
variable {X Y Z : Scheme.{0}}
end GlobalTheory.CechPic
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.CechPic
variable {X Y Z : Scheme.{0}}
end GlobalTheory.CechPic
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.CechPic
variable {X Y Z : Scheme.{0}}
end GlobalTheory.CechPic
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CechPic
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.AbB
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.PackageDescent GlobalTheory.BiextTriv GlobalTheory.GeneratorLaw GlobalTheory.TorusUnit GlobalTheory.CompanionTheory.TorusPic
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
set_option maxHeartbeats 600000
theorem theta_quot {k : Type} [Field k] {H : Host E} (tK : SAB H (Sp k)) (T : TorusExtension tK.G)
    (M : LB T.B.left) (hM : M.IsLB) (hbun : LBIso tK.PP.L (M.pull T.q.left)) :
    letI := T.grpB
    ∃ t : LB.Gen (Theta T.B M), t.IsGen := by
  letI := T.grpB
  have hB := T.isAbelian
  haveI := hB.comm
  have := T.q_hom
  have hL := tK.PP.isLB
  have hGs := tK.semi
  set l := cls tK.PP.L hL with hl
  set m := cls M hM with hm
  have hqm : pull T.q.left m = l := ((cls_eq_iff hL (pull_isLB hM _)).2 hbun).symm
  have lamq : ∀ {Z : Over (Sp k)} (u v : Z ⟶ tK.G), lam m (u ≫ T.q) (v ≫ T.q) = lam l u v := fun u v => by
    rw [← lam_pull, hqm]
  have h0 : lam l (fst tK.G _ * (snd tK.G _ ≫ fst tK.G tK.G)) (snd tK.G (tK.G ⊗ tK.G) ≫ snd tK.G tK.G) -
      lam l (fst tK.G _) (snd tK.G (tK.G ⊗ tK.G) ≫ snd tK.G tK.G) -
      lam l (snd tK.G (tK.G ⊗ tK.G) ≫ fst tK.G tK.G) (snd tK.G (tK.G ⊗ tK.G) ≫ snd tK.G tK.G) = 0 :=
    (cls_cube_three hL _ _ _ (LB.isLB_linComb hL _ _)).symm.trans
      ((cls_eq_zero_iff (LB.isLB_linComb hL _ _)).2 ⟨tK.cub.t, tK.cub.isGen⟩)
  have cubG : ∀ {Z : Over (Sp k)} (u v w : Z ⟶ tK.G), lam l (u * v) w - lam l u w - lam l v w = 0 := by
    intro Z u v w
    have h := congrArg (pull (lift u (lift v w)).left) h0
    simpa only [map_sub, map_zero, pull_lam, MonObj.comp_mul, lift_fst, lift_snd, lift_fst_assoc, lift_snd_assoc] using h
  let D : ∀ {Z : Over (Sp k)}, (Z ⟶ T.B) → (Z ⟶ T.B) → (Z ⟶ T.B) → Pic Z.left := fun x y z =>
    lam m (x * y) z - lam m x z - lam m y z
  have Dpull : ∀ {Z Z' : Over (Sp k)} (h : Z' ⟶ Z) (x y z : Z ⟶ T.B),
      pull h.left (D x y z) = D (h ≫ x) (h ≫ y) (h ≫ z) := by
    intro Z Z' h x y z
    simp only [D, map_sub, pull_lam, MonObj.comp_mul]
  have Dq : ∀ {Z : Over (Sp k)} (u v w : Z ⟶ tK.G), D (u ≫ T.q) (v ≫ T.q) (w ≫ T.q) = 0 := by
    intro Z u v w
    simp only [D]
    rw [← MonObj.mul_comp, lamq, lamq, lamq]
    exact cubG u v w
  have D1l : ∀ {Z : Over (Sp k)} (y z : Z ⟶ T.B), D 1 y z = 0 := by
    intro Z y z
    simp only [D]
    rw [_root_.one_mul, lam_one_left]
    abel
  have D1m : ∀ {Z : Over (Sp k)} (x z : Z ⟶ T.B), D x 1 z = 0 := by
    intro Z x z
    simp only [D]
    rw [_root_.mul_one, lam_one_left]
    abel
  have D1r : ∀ {Z : Over (Sp k)} (x y : Z ⟶ T.B), D x y 1 = 0 := by
    intro Z x y
    simp only [D]
    rw [lam_one_right, lam_one_right, lam_one_right]
    abel
  have sG := hGs.smooth
  have gG := hGs.geomConnected
  have sB := hB.smooth
  have gB := hB.geomConnected
  have one_q : ∀ {Z : Over (Sp k)}, (1 : Z ⟶ tK.G) ≫ T.q = 1 := fun {Z} => MonObj.one_comp _

  have s₁ : ∀ {Z : Over (Sp k)} (x : Z ⟶ T.B) (v w : Z ⟶ tK.G), D x (v ≫ T.q) (w ≫ T.q) = 0 := by
    intro Z x v w
    have := vanish hGs T (tK.G ⊗ tK.G) (smooth_tensor sG sG) (geomConnected_tensor gG gG) (lift η[tK.G] η[tK.G])
      (fun {Z} x y => D x (y ≫ fst _ _ ≫ T.q) (y ≫ snd _ _ ≫ T.q))
      (fun h x y => by
        rw [Dpull]
        simp only [Category.assoc])
      (fun u y => by
        simpa only [Category.assoc] using Dq u (y ≫ fst _ _) (y ≫ snd _ _))
      (fun {Z} x => by
        have e₁ : (toUnit Z ≫ lift η[tK.G] η[tK.G]) ≫ fst tK.G tK.G ≫ T.q = 1 := by
          simp only [Category.assoc, lift_fst_assoc]
          rw [IsMonHom.one_hom]
          rfl
        have e₂ : (toUnit Z ≫ lift η[tK.G] η[tK.G]) ≫ snd tK.G tK.G ≫ T.q = 1 := by
          simp only [Category.assoc, lift_snd_assoc]
          rw [IsMonHom.one_hom]
          rfl
        show D x _ _ = 0
        rw [e₂]
        exact D1r _ _) x (lift v w)
    simpa only [lift_fst_assoc, lift_snd_assoc] using this

  have s₂ : ∀ {Z : Over (Sp k)} (x y : Z ⟶ T.B) (w : Z ⟶ tK.G), D y x (w ≫ T.q) = 0 := by
    intro Z x y w
    have := vanish hGs T (T.B ⊗ tK.G) (smooth_tensor sB sG) (geomConnected_tensor gB gG) (lift η[T.B] η[tK.G])
      (fun {Z} x y => D (y ≫ fst _ _) x (y ≫ snd _ _ ≫ T.q))
      (fun h x y => by
        rw [Dpull]
        simp only [Category.assoc])
      (fun u y => by
        have h := s₁ (y ≫ fst T.B tK.G) u (y ≫ snd T.B tK.G)
        rwa [Category.assoc] at h)
      (fun {Z} x => by
        have e₁ : (toUnit Z ≫ lift η[T.B] η[tK.G]) ≫ snd T.B tK.G ≫ T.q = 1 := by
          simp only [Category.assoc, lift_snd_assoc]
          rw [IsMonHom.one_hom]
          rfl
        show D _ x _ = 0
        rw [e₁]
        exact D1r _ _) x (lift y w)
    simpa only [lift_fst, lift_snd_assoc] using this

  have s₃ : ∀ {Z : Over (Sp k)} (x y z : Z ⟶ T.B), D x y z = 0 := by
    intro Z x y z
    have := vanish hGs T (T.B ⊗ T.B) (smooth_tensor sB sB) (geomConnected_tensor gB gB) (lift η[T.B] η[T.B])
      (fun {Z} z y => D (y ≫ fst _ _) (y ≫ snd _ _) z)
      (fun h x y => by
        rw [Dpull]
        simp only [Category.assoc])
      (fun u y => s₂ (y ≫ snd T.B T.B) (y ≫ fst T.B T.B) u)
      (fun {Z} x => by
        have e₁ : (toUnit Z ≫ lift η[T.B] η[T.B]) ≫ fst T.B T.B = 1 := by
          simp only [Category.assoc, lift_fst]
          rfl
        show D _ _ x = 0
        rw [e₁]
        exact D1l _ _) z (lift x y)
    simpa only [lift_fst, lift_snd] using this
  have hT : (Theta T.B M).IsLB := LB.isLB_linComb hM _ _
  exact (cls_eq_zero_iff hT).1 ((cls_cube_three hM _ _ _ hT).trans (s₃ _ _ _))
end GlobalTheory.CompanionTheory.Ar.AbB
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CechPic
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.AbB
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.PackageDescent GlobalTheory.BiextTriv GlobalTheory.GeneratorLaw GlobalTheory.TorusUnit GlobalTheory.CompanionTheory.TorusPic
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem exists_triple : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (L : Type) [Field L] [CharZero L] (tK : SAB H (Sp L)) (τ : TorusExtension tK.G), ∃ (tB : SAB H (Sp L)) (e : τ.B ≅ tB.G), (letI := τ.grpB; IsMonHom e.hom) ∧ (∀ a, tK.act.act a ≫ τ.q ≫ e.hom = τ.q ≫ e.hom ≫ tB.act.act a) ∧ LBIso tK.PP.L (tB.PP.L.pull (τ.q ≫ e.hom).left) := by
  intro E _ _ _ H L _ _ tK T
  letI := T.grpB
  have hB := T.isAbelian
  haveI := hB.comm
  have hq := T.q_hom
  have hL : tK.PP.L.IsLB := tK.PP.isLB
  obtain ⟨M, hM, hbun⟩ := exists_bundle tK.semi T tK.PP.L hL
  have hqL := pull_isLB hM T.q.left
  obtain ⟨act, hact⟩ := exists_act tK.act T
  have hadj := adj_quot tK T M hM hbun act hact
  obtain ⟨PP, cub, hsym, hPP, -, hprim, hadjP⟩ := GlobalTheory.PrimNorm.exists_primitive_normalisation GlobalTheory.globalFns_holds
    E H _ T.B act M hB hM (theta_quot tK T M hM hbun) hadj
  have hP' := PP.isLB
  have hqm : pull T.q.left (cls M hM) = cls tK.PP.L hL := ((cls_eq_iff hL hqL).2 hbun).symm
  have hpull : pull T.q.left (cls PP.L hP') = cls tK.PP.L hL := by
    have h := (cls_eq_iff hL (LB.isLB_linComb hL _ _)).2 tK.prim
    have h' := (cls_eq_iff hP' (LB.isLB_linComb hM _ _)).2 hPP
    have e : cls tK.PP.L hL = lam (cls tK.PP.L hL) (𝟙 _) (tK.act.act H.w0) := h.trans (cls_cube_two hL _ _ _)
    have e' : cls PP.L hP' = lam (cls M hM) (𝟙 _) (act.act H.w0) := h'.trans (cls_cube_two hM _ _ _)
    rw [e', pull_lam, ← hact, Category.comp_id, ← Category.id_comp T.q, ← Category.assoc, Category.comp_id,
      ← lam_pull, hqm, ← e]
  have hfin : LBIso tK.PP.L (PP.L.pull T.q.left) := by
    rw [← cls_eq_iff hL (pull_isLB hP' _), cls_pull hP', hpull]
  refine ⟨⟨T.B, GlobalTheory.isSemiAbelian_of_isAbelianScheme T.B hB, act, PP, cub, hsym, hadjP, hprim⟩, Iso.refl _,
    ?_, fun a => ?_, ?_⟩
  · exact inferInstanceAs (IsMonHom (𝟙 T.B))
  · simpa using hact a
  · simpa using hfin
end GlobalTheory.CompanionTheory.Ar.AbB
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.torus_extension_abelian_quotient : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (L : Type) [Field L] [CharZero L] (tK : SAB H (Sp L)) (τ : TorusExtension tK.G), ∃ (tB : SAB H (Sp L)) (e : τ.B ≅ tB.G), (letI := τ.grpB; IsMonHom e.hom) ∧ (∀ a, tK.act.act a ≫ τ.q ≫ e.hom = τ.q ≫ e.hom ≫ tB.act.act a) ∧ LBIso tK.PP.L (tB.PP.L.pull (τ.q ≫ e.hom).left) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.AbB.exists_triple | exact GlobalTheory.CompanionTheory.Ar.AbB.exists_triple | (intros; apply GlobalTheory.CompanionTheory.Ar.AbB.exists_triple <;> assumption)
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar
theorem abPart_exists (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (S : Scheme.{0}) (t : SAB H S)
    (L : Type) [Field L] [NumberField L] (z : Sp L ⟶ S) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (e : L →+* L'), Nonempty (AbPart t (spMap e ≫ z)) := by
  obtain ⟨L', _, _, hfin, ⟨τ⟩⟩ := GlobalTheory.T.exists_torus_extension_finite S t.G t.semi L z
  have : CharZero L' := charZero_of_injective_algebraMap (algebraMap L L').injective
  have : NumberField L' := NumberField.of_module_finite L L'
  obtain ⟨PP', cub, sym, adj, prim, m, -⟩ := sabPull Out.proved_CubePullSt (spMap (algebraMap L L') ≫ z) t
  obtain ⟨tB, e, he, ha, hp⟩ := GlobalTheory.T.torus_extension_abelian_quotient E H L'
    ⟨(Over.pullback (spMap (algebraMap L L') ≫ z)).obj t.G, IsSemiAbelian.pullback _ t.G t.semi,
      OAct.pullback _ t.G t.act, PP', cub, sym, adj, prim⟩ τ
  exact ⟨L', _, inferInstance, algebraMap L L', ⟨⟨_, m, τ, tB, e, he, ha, hp⟩⟩⟩
end GlobalTheory.CompanionTheory.Ar
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (S : Scheme.{0}) (t : SAB H S) (L : Type) [Field L] [NumberField L] (z : Sp L ⟶ S), ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (e : L →+* L'), Nonempty (AbPart t (spMap e ≫ z)) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.abPart_exists | exact GlobalTheory.CompanionTheory.Ar.abPart_exists | (intros; apply GlobalTheory.CompanionTheory.Ar.abPart_exists <;> assumption)
