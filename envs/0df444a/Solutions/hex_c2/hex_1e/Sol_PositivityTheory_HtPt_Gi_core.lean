-- Prove2me | solution 1 for PositivityTheory.HtPt.Gi.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:42:07.775637+00:00
-- url     : https://prove2.me/submissions/f00373b4-0f2b-4c55-8557-1252e12e3ffb

import Definitions.hex_41.hex_aa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfMain
import Definitions.hex_96.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GiResGeo
import Theorems.hex_97.hex_ea.Thm_PositivityTheory_HtPt_Gi_taut_mem
import Theorems.hex_57.hex_f6.Thm_PositivityTheory_HtPt_Gi_val_taut
import Theorems.hex_d5.hex_bf.Thm_PositivityTheory_HtPt_Gi_fac_taut
import Theorems.hex_67.hex_7a.Thm_PositivityTheory_HtPt_Gi_val_comp
import Theorems.hex_fc.hex_08.Thm_PositivityTheory_HtPt_Gi_comp_mem
import Theorems.hex_2a.hex_1c.Thm_PositivityTheory_HtPt_Gi_val_fac
import Theorems.hex_08.hex_19.Thm_PositivityTheory_HtPt_Gi_pt_ext
import Theorems.hex_01.hex_26.Thm_PositivityTheory_HtPt_Gi_val_congr
import Theorems.hex_1a.hex_6a.Thm_PositivityTheory_HtPt_Gi_affOver_finite
import Theorems.hex_54.hex_39.Thm_CoverDenseAlt_val_comp
import Theorems.hex_dd.hex_9a.Thm_CoverDenseAlt_val_congr
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c5.hex_77.Thm_GlobalTheory_ZH_RatModel_IsHom_val_comp
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_cc.hex_69.Thm_PositivityTheory_HtPt_Twhopf_mem_of_finite
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_8d.hex_ba.Thm_ReciprocityTheory_AnForm_R_val_comp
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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar.BT
  GlobalTheory.CompanionTheory.Ar.BT.SubOrder PositivityTheory.HtPt.Twhopf
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gi
variable {R : Type} [CommRing R] [IsLocalRing R] {W W' : Over (Spec (CommRingCat.of R))} [GrpObj W']
set_option maxHeartbeats 400000
namespace PositivityTheory.HtPt.Gi
theorem _root_.solution {N : ℕ} (j : W ⟶ W') (hinj : ∀ (Y) (y y' : Y ⟶ W), y ≫ j = y' ≫ j → y = y')
    (hker : ∀ (Y) (z : Y ⟶ W'), z ^ N = 1 ↔ ∃ y, y ≫ j = z) (U : W.left.Opens) (U' : W'.left.Opens)
    (hF : IsFinite (U.ι ≫ W.hom)) (hF' : IsFinite (U'.ι ≫ W'.hom))
    (hU : ∀ x : W.left, W.hom x = IsLocalRing.closedPoint R → x ∈ U)
    (hU' : ∀ x : W'.left, W'.hom x = IsLocalRing.closedPoint R → x ∈ U') :
    ∃ r : Γ(W'.left, U') →+* Γ(W.left, U), Function.Surjective r ∧
      (∀ (z : genPt R ⟶ W) h, ∃ h', ∀ s, valAt z.left U h (r s) = valAt (z ≫ j).left U' h' s) ∧
      ∀ I : Ideal Γ(W'.left, U'), (∀ s c, (∀ (z : genPt R ⟶ W') h, ∃ hN h1, valAt z.left U' h c =
        valAt (z ^ N).left U' hN s - valAt (1 : genPt R ⟶ W').left U' h1 s) → c ∈ I) → RingHom.ker r ≤ I := by
  have hA : IsAffineOpen U := isAffine_of_isAffineHom (U.ι ≫ W.hom)
  have hA' : IsAffineOpen U' := isAffine_of_isAffineHom (U'.ι ≫ W'.hom)
  have hY := affOver_finite hA hF
  have hY' := affOver_finite hA' hF'
  have m1 : ∀ a : affOver hA ⟶ W', ⊤ ≤ a.left ⁻¹ᵁ U' := fun a z _ => mem_of_finite U' hU' _ hY a z
  have m2 : ∀ a : affOver hA' ⟶ W', ⊤ ≤ a.left ⁻¹ᵁ U' := fun a z _ => mem_of_finite U' hU' _ hY' a z
  let r : Γ(W'.left, U') →+* Γ(W.left, U) := valHom (B := Γ(W.left, U)) (taut hA ≫ j).left U' (m1 _)
  have hr : ∀ {B : Type} [CommRing B] {f : Spec (CommRingCat.of B) ⟶ _} (z : Over.mk f ⟶ W) h,
      ∃ h', ∀ s, valHom (B := B) z.left U h (r s) = valHom (B := B) (z ≫ j).left U' h' s := by
    intro B _ f z h
    have e : z ≫ j = fac hA z h ≫ taut hA ≫ j := by rw [← Category.assoc, fac_taut]
    obtain ⟨h', e'⟩ := val_fac hA hA' _ (m1 _) z h _ e
    exact ⟨h', fun s => (e' s).symm⟩
  let δ : Γ(W'.left, U') → Γ(W'.left, U') := fun s =>
    valHom (B := Γ(W'.left, U')) (taut hA' ^ N).left U' (m2 _) s -
      valHom (B := Γ(W'.left, U')) (1 : affOver hA' ⟶ W').left U' (m2 _) s
  have hδ : ∀ {B : Type} [CommRing B] {f : Spec (CommRingCat.of B) ⟶ _} (z : Over.mk f ⟶ W') h,
      ∃ hN h1, ∀ s, valHom (B := B) z.left U' h (δ s) =
        valHom (B := B) (z ^ N).left U' hN s - valHom (B := B) (1 : Over.mk f ⟶ W').left U' h1 s := by
    intro B _ f z h
    have e : z ^ N = fac hA' z h ≫ taut hA' ^ N := by rw [MonObj.comp_pow, fac_taut]
    have e1 : (1 : Over.mk f ⟶ W') = fac hA' z h ≫ 1 := (MonObj.comp_one _).symm
    obtain ⟨hN, eN⟩ := val_fac hA' hA' _ (m2 _) z h _ e
    obtain ⟨h1, e1⟩ := val_fac hA' hA' _ (m2 _) z h _ e1
    exact ⟨hN, h1, fun s => (map_sub _ _ _).trans (congrArg₂ (· - ·) (eN s).symm (e1 s).symm)⟩
  let I₀ : Ideal Γ(W'.left, U') := Ideal.span (Set.range δ)
  let π := Ideal.Quotient.mk I₀
  let f₀ := Spec.map (CommRingCat.ofHom π) ≫ hA'.fromSpec ≫ W'.hom
  let q : Over.mk f₀ ⟶ affOver hA' := Over.homMk (Spec.map (CommRingCat.ofHom π)) rfl
  have hf₀ : IsFinite (Over.mk f₀).hom := by
    have : IsFinite (Spec.map (CommRingCat.ofHom π)) :=
      (IsFinite.SpecMap_iff _).2 (RingHom.Finite.of_surjective π Ideal.Quotient.mk_surjective)
    have : IsFinite (hA'.fromSpec ≫ W'.hom) := hY'
    exact inferInstanceAs (IsFinite (Spec.map (CommRingCat.ofHom π) ≫ hA'.fromSpec ≫ W'.hom))
  have hqm := comp_mem q _ (taut_mem hA') _ rfl
  have hq : ∀ s, valHom (B := _ ⧸ I₀) (q ≫ taut hA').left U' hqm s = π s := fun s => by
    rw [val_comp (B := Γ(W'.left, U')) hA' q π rfl _ (taut_mem hA') _ rfl _ s, val_taut]
  have hqN : (q ≫ taut hA') ^ N = 1 := by
    obtain ⟨hN, h1, e⟩ := hδ (q ≫ taut hA') hqm
    refine pt_ext hA' _ _ hN h1 fun s => ?_
    rw [← sub_eq_zero, ← e, hq]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨s, rfl⟩)
  obtain ⟨y, hy⟩ := (hker _ _).1 hqN
  have hym : ⊤ ≤ y.left ⁻¹ᵁ U := fun z _ => mem_of_finite U hU _ hf₀ y z
  have hyr : ∀ s, valHom (B := _ ⧸ I₀) y.left U hym (r s) = π s := fun s => by
    obtain ⟨h', e⟩ := hr (B := _ ⧸ I₀) (f := f₀) y hym
    exact (e s).trans ((val_congr hy h' hqm s).trans (hq s))
  refine ⟨r, fun s => ?_, fun z h => hr z h, fun I hI s hs => ?_⟩
  · have h0 : ∀ a ∈ I₀, r a = 0 := by
      intro a ha
      refine (show I₀ ≤ RingHom.ker r from Ideal.span_le.2 ?_) ha
      rintro _ ⟨t, rfl⟩
      obtain ⟨hN, h1, e⟩ := hδ (B := Γ(W.left, U)) (taut hA ≫ j) (m1 _)
      have e1 : (taut hA ≫ j) ^ N = 1 := (hker _ _).2 ⟨_, rfl⟩
      refine (e t).trans (sub_eq_zero.2 ?_)
      exact val_congr (B := Γ(W.left, U)) e1 hN h1 t
    let rb := Ideal.Quotient.lift I₀ r h0
    have e0 : Spec.map (CommRingCat.ofHom rb) ≫ Spec.map (CommRingCat.ofHom π) = Spec.map (CommRingCat.ofHom r) := by
      rw [← Spec.map_comp]
      rfl
    let v : affOver hA ⟶ Over.mk f₀ := Over.homMk (Spec.map (CommRingCat.ofHom rb)) (by
      change _ ≫ Spec.map (CommRingCat.ofHom π) ≫ _ = _
      rw [← Category.assoc, e0]
      exact Over.w (fac (B := Γ(W.left, U)) hA' (taut hA ≫ j) (m1 _)))
    have e1 : v ≫ q = fac (B := Γ(W.left, U)) hA' (taut hA ≫ j) (m1 _) := Over.OverMorphism.ext e0
    have e2 : taut hA = v ≫ y := hinj _ _ _ (by
      rw [Category.assoc, hy, ← Category.assoc, e1, fac_taut])
    have e3 := val_comp (C := Γ(W.left, U)) hA v rb rfl y hym _ e2 (taut_mem hA) s
    rw [val_taut] at e3
    obtain ⟨s', hs'⟩ := Ideal.Quotient.mk_surjective (valHom (B := _ ⧸ I₀) y.left U hym s)
    exact ⟨s', by rw [e3, ← hs']; rfl⟩
  · have h1 : s ∈ I₀ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have := hyr s
      rw [(RingHom.mem_ker).1 hs, map_zero] at this
      exact this.symm
    refine (show I₀ ≤ I from Ideal.span_le.2 ?_) h1
    rintro _ ⟨t, rfl⟩
    refine hI t _ fun z h => ?_
    obtain ⟨hN, h1, e⟩ := hδ z h
    exact ⟨hN, h1, e t⟩
end PositivityTheory.HtPt.Gi
