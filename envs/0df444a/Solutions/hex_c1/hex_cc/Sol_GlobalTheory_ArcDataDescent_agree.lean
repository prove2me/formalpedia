-- Prove2me | solution 1 for GlobalTheory.ArcDataDescent.agree
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:16:35.174915+00:00
-- url     : https://prove2.me/submissions/d148e3c6-b8f5-43d1-9d3e-ad3a6763cbb9

import Mathlib
import Definitions.hex_60.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDescOfPoints
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsQkPullEquiv
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Definitions.hex_85.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsWitOfPull
import Definitions.hex_d2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkDescendsAlongBaseChange
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Definitions.hex_c6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ArcDataSpecialiseAtUniformiser
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_32.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRingActionOfIsPullDeg
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_7e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPelUnifPull
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Theorems.hex_b1.hex_64.Thm_GlobalTheory_ArcDataDescent_exists_genericPt
import Theorems.hex_bc.hex_34.Thm_GlobalTheory_ArcDataDescent_exists_match
import Theorems.hex_e2.hex_d8.Thm_GlobalTheory_DegPull_exists_isPullDeg
import Theorems.hex_f6.hex_6f.Thm_GlobalTheory_MatchRigid_rigid
import Theorems.hex_7c.hex_37.Thm_GlobalTheory_TauPull_tauBimult_pull
import Theorems.hex_41.hex_dd.Thm_GlobalTheory_exists_oAct_of_isPullDeg
import Theorems.hex_ab.hex_6a.Thm_GlobalTheory_exists_qk_pull_equiv
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 3200000


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.ArcDataDescent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {W₀ : ValuationSubring ℂ}
  {Y : Model Xo c (c.V W₀).subtype} {O' : Type} [CommRing O'] [IsDomain O'] [CharZero O'] {b : c.V W₀ →+* O'}
  {a : ArcIn D l (c.V W₀).subtype O' b}
  {R V : Type} [CommRing R] [IsDomain R] [CommRing V] [IsDomain V] {I : Ideal R} {I' : Ideal V} {f : O' →+* R} {u : R}
  {χ : Sp R ⟶ Y.X} {t : SAB H (Sp R)} {g : R →+* V}
set_option maxHeartbeats 3200000
theorem solution (hL : Laws) (h2 : Laws2) (h5 : Laws5) (hR : AdmBase R I) (hV : AdmBase V I') (hf : Function.Injective f)
    (hg : Function.Injective g) (y : Sp (FractionRing R) ⟶ Xo.XF c) (hy : y ≫ Y.j = jK R ≫ χ) (m : SABMap t Y.t χ)
    (P : PELUnif I t) (hT : P.TorsionIso) (W : ArcWit Y a I' (g.comp f) (g u) (spMap g ≫ χ))
    (hD : IsPullDeg g P.D.toPre W.P.D.toPre)
    (bc : W.t.G ≅ (Over.pullback (specOf g)).obj t.G) (mbc : IsMonHom bc.hom) (hPU : IsPullUnif g hD bc P.U W.P.U)
    (hm : W.m.φ = (bc.hom.left ≫ pullback.fst t.G.hom (specOf g)) ≫ m.φ)
    (xl : ∀ (x : 𝓞 E) y, hD.xe (x • y) = x • hD.xe y)
    (el : letI := H.starRing; ∀ x, W.P.oD.onB.act x ≫ hD.e.hom =
      hD.e.hom ≫ (Over.pullback (specOf g)).map (P.oD.onB.act x))
    (S : Type) [Field S] (i₁ i₂ : V →+* S) (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    (x₁ x₂ : Sp S ⟶ W.P.D.toPre.P.A.left) (hx₁ : x₁ ≫ W.P.D.toPre.P.A.hom = spMap i₁)
    (hx₂ : x₂ ≫ W.P.D.toPre.P.A.hom = spMap i₂)
    (hx : x₁ ≫ hD.e.hom.left ≫ pullback.fst P.D.toPre.P.A.hom (specOf g) =
      x₂ ≫ hD.e.hom.left ≫ pullback.fst P.D.toPre.P.A.hom (specOf g)) : x₁ ≫ W.φ = x₂ ≫ W.φ := by
  letI := H.starRing
  have gD := pull_grp hD
  have k₀ : ∀ (x : Sp S ⟶ W.P.D.toPre.P.A.left) (i : V →+* S), x ≫ W.P.D.toPre.P.A.hom = spMap i →
      (x ≫ hD.e.hom.left ≫ pullback.fst P.D.toPre.P.A.hom (specOf g)) ≫ P.D.toPre.P.A.hom = spMap (i.comp g) :=
    fun x i e => by rw [Category.assoc, gD.1.w, reassoc_of% e, spMap_comp]
  obtain ⟨h, e₁⟩ : ∃ h : R →+* S, h = i₁.comp g := ⟨_, rfl⟩
  have e₂ : h = i₂.comp g := e₁.trans (congrArg (fun q => q.hom)
    (Spec.map_injective ((k₀ x₁ i₁ hx₁).symm.trans ((congrArg (· ≫ _) hx).trans (k₀ x₂ i₂ hx₂)))))
  have hh : Function.Injective h := by rw [e₁]; exact hi₁.comp hg
  obtain ⟨Wo, hWo, hψ⟩ := h5.psiOnExists R I hR P.D
  have hgen : (specOf h).base (genericPoint (Spec (CommRingCat.of S))) ∈ Wo := by
    have : (specOf h).base (genericPoint (Spec (CommRingCat.of S))) = genericPoint (Spec (CommRingCat.of R)) := by
      rw [genericPoint_eq_bot_of_affine, genericPoint_eq_bot_of_affine]
      exact PrimeSpectrum.ext (Ideal.comap_bot_of_injective h hh)
    rw [this]; exact hWo
  obtain ⟨N, hN, -⟩ := DegPull.exists_isPullDeg hL.polBaseChange R S h P.D.toPre Wo hψ hgen
  obtain ⟨modN, oN, xlN, elN⟩ := exists_oAct_of_isPullDeg hL.globalFns R S h P.D.toPre N hN (𝓞 E) P.oD
  have bN := TauPull.tauBimult_pull hL.globalFns hN P.D.tau_bimult
  let xD : W.P.D.toPre.X ≃ₗ[𝓞 E] P.D.toPre.X := { hD.xe with map_smul' := xl }
  let xN : N.X ≃ₗ[𝓞 E] P.D.toPre.X := { hN.xe with map_smul' := xlN }
  let e : a.D₀.X ≃ₗ[𝓞 E] N.X := (W.e.trans xD).trans xN.symm
  have hxe : ∀ y, hN.xe (e y) = hD.xe (W.e y) := fun y => xN.apply_symm_apply _
  obtain ⟨r₁, he₁, w₁, a₁, b₁, M₁, L₁⟩ := exists_match hL h2 hR hV hg m P W hD bc mbc hPU hm el N oN hN elN e hxe i₁ hi₁ e₁
  obtain ⟨r₂, he₂, w₂, a₂, b₂, M₂, L₂⟩ := exists_match hL h2 hR hV hg m P W hD bc mbc hPU hm el N oN hN elN e hxe i₂ hi₂ e₂
  obtain ⟨hφ, -, -⟩ := MatchRigid.rigid hL h2 E H D l c W₀ O' b a S (h.comp f) (h u) (hh.comp hf) N oN _ _ he₁ he₂ w₁ w₂ e e
    bN M₁ M₂ (fun _ => rfl) (fun F _ _ _ _ uF ha hu v hv q₀ q₁ q₂ hq₀ hy₁ hy₂ hg₁ hg₂ => by
      let ga : FractionRing R →+* F := IsFractionRing.lift
        (g := (algebraMap (FractionRing S) F).comp ((algebraMap S (FractionRing S)).comp h))
        ((algebraMap (FractionRing S) F).injective.comp ((IsFractionRing.injective S _).comp hh))
      letI := ga.toAlgebra
      have hF : ∀ x : R, algebraMap (FractionRing R) F (algebraMap R (FractionRing R) x) =
          algebraMap (FractionRing S) F (algebraMap S (FractionRing S) (h x)) := fun x =>
        IsFractionRing.lift_algebraMap _ x
      obtain ⟨τ, hτ, hτ', -⟩ := exists_qk_pull_equiv hL h2 R S h P.D.toPre N hN P.D.tau_bimult bN F hF l.M
      obtain ⟨p₁, rfl⟩ := τ.surjective q₁
      obtain ⟨p₂, rfl⟩ := τ.surjective q₂
      have hyF : (jFK (R := R) F ≫ y) ≫ Y.j = jFK (R := R) F ≫ jK R ≫ χ := by rw [Category.assoc, hy]
      have hσw : (Y.oF.eta v).left ≫ Y.oF.t.G.hom = 𝟙 _ := Over.w (Y.oF.eta v)
      have hmw : Y.m.φ ≫ Y.t.G.hom = Y.oF.t.G.hom ≫ Y.jQ ≫ pullback.fst _ _ := Y.m.cart.1.w
      have hc0 : ((jFK (R := R) F ≫ y) ≫ (Y.oF.eta v).left ≫ Y.m.φ) ≫ Y.t.G.hom = (jFK (R := R) F ≫ jK R) ≫ χ := by
        simp only [Category.assoc]
        rw [hmw, reassoc_of% hσw]
        simpa only [Category.assoc, Model.j] using hyF
      obtain ⟨x, hx⟩ := exists_genericPt P (m.cart.1.lift _ _ hc0) (m.cart.1.lift_snd _ _ hc0)
      have hx' : x.left ≫ P.U.gen.inv.left ≫ pullback.fst t.G.hom (jK R) ≫ m.φ =
          (jFK (R := R) F ≫ y) ≫ (Y.oF.eta v).left ≫ Y.m.φ := by
        rw [reassoc_of% hx]; exact m.cart.1.lift_fst _ _ hc0
      have A₁ := L₁ F hF uF (fun x => (ha x).trans (hF _).symm) (hu.trans (hF _).symm) _ hyF v hv q₀ p₁ _ x hq₀
        ((hτ p₁ _).1 rfl).1 ((hτ p₁ _).1 rfl).2 hy₁ hg₁ hx'
      have A₂ := L₂ F hF uF (fun x => (ha x).trans (hF _).symm) (hu.trans (hF _).symm) _ hyF v hv q₀ p₂ _ x hq₀
        ((hτ p₂ _).1 rfl).1 ((hτ p₂ _).1 rfl).2 hy₂ hg₂ hx'
      obtain ⟨fn, f₁, -, f₂, -⟩ := hT F l.M (le_trans (by norm_num) l.three_le)
      exact (hτ' p₁ p₂).1 ((f₂ p₁ p₂).1 (((f₁ p₁ x).1 A₁).symm.trans ((f₁ p₂ x).1 A₂))))
  have gN := pull_grp hN
  have w₀ := (k₀ x₁ i₁ hx₁).trans ((congrArg spMap e₁.symm).trans (Category.id_comp _).symm)
  have z₁ := gN.1.lift_fst _ _ w₀
  have z₂ := gN.1.lift_snd _ _ w₀
  have c₁ : gN.1.lift _ _ w₀ ≫ r₁ = x₁ := gD.1.hom_ext (by rw [Category.assoc, b₁, z₁])
    (by rw [Category.assoc, a₁, reassoc_of% z₂, hx₁])
  have c₂ : gN.1.lift _ _ w₀ ≫ r₂ = x₂ := gD.1.hom_ext (by rw [Category.assoc, b₂, z₁, hx])
    (by rw [Category.assoc, a₂, reassoc_of% z₂, hx₂])
  rw [← c₁, Category.assoc, hφ, ← Category.assoc, c₂]
