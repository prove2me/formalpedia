-- Prove2me | solution 1 for AnalyticReference.An.exists_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:15:37.886143+00:00
-- url     : https://prove2.me/submissions/41df9d29-74fb-4ba7-a5b4-b2ebadb0e7a6

import Mathlib
import Definitions.hex_b7.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSegreChartFrames
import Definitions.hex_21.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAtStatement
import Definitions.hex_80.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConstantsInCoordRatioFieldStatement
import Definitions.hex_9f.hex_a2.Def_Development_WeilBound_CoreStatements_CentralCharts_AnalyticAtEval
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


section
noncomputable section
namespace AnalyticReference.An
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open Filter Topology
section Pt
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
private theorem valAt_unique_lemma (hg : IsCptGen ξ) {z : Spec (CommRingCat.of ℂ) ⟶ X} {a : Ω} {r r' : ℂ}
    (h : ValAt ξ z a r) (h' : ValAt ξ z a r') : r = r' := by
  obtain ⟨h1, s, hs, rfl⟩ := h
  obtain ⟨h2, s', hs', rfl⟩ := h'
  rw [hg.inj ⟨centre z, h1⟩ (hs.trans hs'.symm)]
private theorem valAt_mul_lemma_2 {z : Spec (CommRingCat.of ℂ) ⟶ X} {a b : Ω} {r s : ℂ}
    (h : ValAt ξ z a r) (h' : ValAt ξ z b s) : ValAt ξ z (a * b) (r * s) := by
  obtain ⟨hz, s1, hs, hs'⟩ := h
  obtain ⟨hz', s2, ht, ht'⟩ := h'
  refine ⟨hz, s1 * s2, by rw [map_mul, hs, ht], ?_⟩
  rw [← hs', ← ht']
  exact map_mul _ s1 s2
private theorem valAt_add_lemma_12 {z : Spec (CommRingCat.of ℂ) ⟶ X} {a b : Ω} {r s : ℂ}
    (h : ValAt ξ z a r) (h' : ValAt ξ z b s) : ValAt ξ z (a + b) (r + s) := by
  obtain ⟨hz, s1, hs, hs'⟩ := h
  obtain ⟨hz', s2, ht, ht'⟩ := h'
  refine ⟨hz, s1 + s2, by rw [map_add, hs, ht], ?_⟩
  rw [← hs', ← ht']
  exact map_add _ s1 s2
private theorem valAt_intCast_lemma_13 {z : Spec (CommRingCat.of ℂ) ⟶ X} (h : genPt ξ ⤳ centre z) (m : ℤ) :
    ValAt ξ z (m : Ω) (m : ℂ) := by
  refine ⟨h, (m : ↑(X.presheaf.stalk (centre z))), by simp, ?_⟩
  exact map_intCast _ m
private theorem valAt_inv_lemma_4 {z : Spec (CommRingCat.of ℂ) ⟶ X} {a : Ω} {r : ℂ}
    (h : ValAt ξ z a r) (hr : r ≠ 0) : ValAt ξ z a⁻¹ r⁻¹ := by
  obtain ⟨hz, t, ht, ht'⟩ := h
  have hu : IsUnit t :=
    (Scheme.isLocalHom_stalkClosedPointTo z).map_nonunit t (by rw [ht']; exact hr.isUnit)
  have key : ∀ {L : Type} [Field L] (φ : ↑(X.presheaf.stalk (centre z)) →+* L),
      φ ↑hu.unit⁻¹ = (φ t)⁻¹ := fun φ =>
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, hu.val_inv_mul, map_one])
  refine ⟨hz, ↑hu.unit⁻¹, ?_, ?_⟩
  · exact (key (genMap ξ ⟨centre z, hz⟩)).trans (congrArg (·⁻¹) ht)
  · exact (key (Scheme.stalkClosedPointTo z).hom).trans (congrArg (·⁻¹) ht')
end Pt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ} {Ω : Type} [Field Ω]
  [CharZero Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
private theorem exists_cst_val_lemma (𝔐 : HodgeCpt Y S y) (z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X) (b : 𝓞 c.F) :
    ∃ r : ℂ, ValAt 𝔐.ξ z (𝔐.cst (algebraMap (𝓞 c.F) c.F b)) r := by
  have hgen : ∀ (h : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (𝓞 c.F))),
      h = Spec.map (CommRingCat.ofHom (𝔐.cst.comp (algebraMap (𝓞 c.F) c.F))) → ∀ x,
      (Scheme.stalkClosedPointTo h).hom ((Spec (CommRingCat.of (𝓞 c.F))).presheaf.germ ⊤ _ trivial x) =
        𝔐.cst (algebraMap _ _ ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 c.F))).hom x)) := by
    rintro h rfl x
    exact congrArg (fun φ => φ.hom x) (Scheme.germ_stalkClosedPointTo_Spec (R := CommRingCat.of (𝓞 c.F))
      (S := CommRingCat.of Ω) (CommRingCat.ofHom (𝔐.cst.comp (algebraMap (𝓞 c.F) c.F))))
  have hG : 𝔐.ξ ≫ (𝔐.f ≫ Y.s) = Spec.map (CommRingCat.ofHom (𝔐.cst.comp (algebraMap (𝓞 c.F) c.F))) :=
    𝔐.cst_over
  have h := 𝔐.all (centre z)
  have e2 := hgen _ hG ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 c.F))).inv.hom b)
  rw [Scheme.stalkClosedPointTo_comp] at e2
  have hsp := Scheme.Hom.stalkSpecializes_stalkMap (𝔐.f ≫ Y.s) _ _ h
  refine ⟨_, h, (𝔐.f ≫ Y.s).stalkMap (centre z) ((Spec (CommRingCat.of (𝓞 c.F))).presheaf.germ ⊤ _ trivial
    ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 c.F))).inv.hom b)), ?_, rfl⟩
  have hm : (Spec (CommRingCat.of (𝓞 c.F))).presheaf.germ ⊤ _ trivial ≫ (𝔐.f ≫ Y.s).stalkMap (centre z) ≫
      𝔐.X.presheaf.stalkSpecializes h = (Spec (CommRingCat.of (𝓞 c.F))).presheaf.germ ⊤ _ trivial ≫
      (𝔐.f ≫ Y.s).stalkMap (genPt 𝔐.ξ) := by
    rw [← hsp, ← Category.assoc]
    congr 1
    exact TopCat.Presheaf.germ_stalkSpecializes _ _ _
  have h3 := congrArg (fun φ => (φ ≫ Scheme.stalkClosedPointTo 𝔐.ξ).hom ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 c.F))).inv.hom b)) hm
  simp only [Iso.inv_hom_id_apply] at e2
  exact h3.trans e2
end AnalyticReference.An
end
end

set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open Filter Topology
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ} {Ω : Type} [Field Ω]
  [CharZero Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
namespace AnalyticReference.An
theorem _root_.solution (𝔐 : HodgeCpt Y S y) {z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X} {w : (Σ k, J k) → ℂ}
    (hz : CoordsAt 𝔐.ξ y z w) : ∃ s : c.F →+* ℂ, ∀ a, ValAt 𝔐.ξ z (𝔐.cst a) (s a) := by
  have h0 : genPt 𝔐.ξ ⤳ centre z := 𝔐.all _
  have hex : ∀ a : c.F, ∃ r : ℂ, ValAt 𝔐.ξ z (𝔐.cst a) r := by
    intro a
    haveI := c.fin
    have hx : IsAlgebraic ℤ a := IsFractionRing.isAlgebraic_iff ℤ ℚ c.F |>.mpr (.of_finite ℚ a)
    obtain ⟨m, b, hm, hmb⟩ := hx.exists_nsmul_eq (𝓞 c.F)
    obtain ⟨r, hr⟩ := exists_cst_val_lemma 𝔐 z b
    have hmi : ValAt 𝔐.ξ z (m : Ω) (m : ℂ) := by
      simpa using valAt_intCast_lemma_13 (ξ := 𝔐.ξ) h0 (m : ℤ)
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
    have hmΩ : (m : Ω) ≠ 0 := Nat.cast_ne_zero.2 hm
    have e : 𝔐.cst a = 𝔐.cst (algebraMap (𝓞 c.F) c.F b) * (m : Ω)⁻¹ := by
      rw [← hmb, nsmul_eq_mul, map_mul, map_natCast]
      field_simp
    rw [e]
    exact ⟨_, valAt_mul_lemma_2 hr (valAt_inv_lemma_4 hmi hmC)⟩
  choose sv hsv using hex
  have hu : ∀ a r, ValAt 𝔐.ξ z (𝔐.cst a) r → sv a = r := fun a r h =>
    valAt_unique_lemma 𝔐.tie.gen (hsv a) h
  let s : c.F →+* ℂ :=
    { toFun := sv
      map_one' := hu _ _ (by rw [map_one]; simpa using valAt_intCast_lemma_13 (ξ := 𝔐.ξ) h0 1)
      map_mul' := fun a b => hu _ _ (by rw [map_mul]; exact valAt_mul_lemma_2 (hsv a) (hsv b))
      map_zero' := hu _ _ (by rw [map_zero]; simpa using valAt_intCast_lemma_13 (ξ := 𝔐.ξ) h0 0)
      map_add' := fun a b => hu _ _ (by rw [map_add]; exact valAt_add_lemma_12 (hsv a) (hsv b)) }
  exact ⟨s, hsv⟩
end AnalyticReference.An
