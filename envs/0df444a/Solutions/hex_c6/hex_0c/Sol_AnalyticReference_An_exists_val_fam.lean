-- Prove2me | solution 1 for AnalyticReference.An.exists_val_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:28:44.245265+00:00
-- url     : https://prove2.me/submissions/1a378774-019c-4a21-9df6-570ab0c9bf1a

import Mathlib
import Definitions.hex_b7.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSegreChartFrames
import Definitions.hex_21.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAtStatement
import Definitions.hex_80.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConstantsInCoordRatioFieldStatement
import Definitions.hex_9f.hex_a2.Def_Development_WeilBound_CoreStatements_CentralCharts_AnalyticAtEval
import Theorems.hex_60.hex_57.Thm_AnalyticReference_An_analyticAt_eval
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_09.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_ChartFrames_inFrameDomain_of_unitAt
import Theorems.hex_8e.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_ChartFrames_unitAt_of_isUnit
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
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
private theorem valAt_sub_lemma_3 {z : Spec (CommRingCat.of ℂ) ⟶ X} {a b : Ω} {r s : ℂ}
    (h : ValAt ξ z a r) (h' : ValAt ξ z b s) : ValAt ξ z (a - b) (r - s) := by
  obtain ⟨hz, s1, hs, hs'⟩ := h
  obtain ⟨hz', s2, ht, ht'⟩ := h'
  refine ⟨hz, s1 - s2, by rw [map_sub, hs, ht], ?_⟩
  rw [← hs', ← ht']
  exact map_sub _ s1 s2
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
private theorem unitAt_of_valAt_lemma_5 {z : Spec (CommRingCat.of ℂ) ⟶ X} {a : Ω} {r : ℂ}
    (h : ValAt ξ z a r) (hr : r ≠ 0) : ∃ hz : genPt ξ ⤳ centre z, unitAt ξ ⟨centre z, hz⟩ a := by
  obtain ⟨hz, t, ht, ht'⟩ := h
  have hu : IsUnit t :=
    (Scheme.isLocalHom_stalkClosedPointTo z).map_nonunit t (by rw [ht']; exact hr.isUnit)
  exact ⟨hz, ht ▸ ChartFrames.unitAt_of_isUnit hu⟩
private theorem valAt_sum_lemma_6 {z : Spec (CommRingCat.of ℂ) ⟶ X} (hz : genPt ξ ⤳ centre z) {I : Type*}
    (s : Finset I) (f : I → Ω) (v : I → ℂ) (h : ∀ i ∈ s, ValAt ξ z (f i) (v i)) :
    ValAt ξ z (∑ i ∈ s, f i) (∑ i ∈ s, v i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using valAt_intCast_lemma_13 (ξ := ξ) hz 0
  | @cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact valAt_add_lemma_12 (h i (Finset.mem_cons_self i s)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))
private theorem valAt_prod_lemma_7 {z : Spec (CommRingCat.of ℂ) ⟶ X} (hz : genPt ξ ⤳ centre z) {I : Type*}
    (s : Finset I) (f : I → Ω) (v : I → ℂ) (h : ∀ i ∈ s, ValAt ξ z (f i) (v i)) :
    ValAt ξ z (∏ i ∈ s, f i) (∏ i ∈ s, v i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using valAt_intCast_lemma_13 (ξ := ξ) hz 1
  | @cons i s hi ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact valAt_mul_lemma_2 (h i (Finset.mem_cons_self i s)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))
private theorem valAt_pow_lemma_8 {z : Spec (CommRingCat.of ℂ) ⟶ X} (hz : genPt ξ ⤳ centre z) {a : Ω} {r : ℂ}
    (h : ValAt ξ z a r) (n : ℕ) : ValAt ξ z (a ^ n) (r ^ n) := by
  simpa using valAt_prod_lemma_7 hz (Finset.range n) (fun _ => a) (fun _ => r) (fun _ _ => h)
private theorem eval₂_div_lemma_9 {L : Type*} [Field L] {d : K → ℕ} {p : MRing J} (hp : IsMultiHomog p d)
    (u : (Σ k, J k) → L) (c : (k : K) → J k) :
    MvPolynomial.eval₂ (Int.castRingHom L) u p / ∏ k, u ⟨k, c k⟩ ^ d k =
      ∑ m ∈ p.support, ((MvPolynomial.coeff m p : ℤ) : L) * ∏ k, ∏ i, (u ⟨k, i⟩ / u ⟨k, c k⟩) ^ m ⟨k, i⟩ := by
  rw [MvPolynomial.eval₂_eq', Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eq_intCast, mul_div_assoc, Fintype.prod_sigma, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← hp m hm k]
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
private theorem valAt_ratio_lemma_10 {z : Spec (CommRingCat.of ℂ) ⟶ X} {w : (Σ k, J k) → ℂ}
    (hz : CoordsAt ξ y z w) (h0 : genPt ξ ⤳ centre z) (c : (k : K) → J k) (hc : ∀ k, IsUnit (w ⟨k, c k⟩))
    {d : K → ℕ} {p : MRing J} (hp : IsMultiHomog p d) :
    ValAt ξ z (MvPolynomial.aeval y p / ∏ k, y ⟨k, c k⟩ ^ d k)
      (MvPolynomial.eval w (MvPolynomial.map (Int.castRingHom ℂ) p) / ∏ k, w ⟨k, c k⟩ ^ d k) := by
  have hr : ∀ k i, ValAt ξ z (y ⟨k, i⟩ / y ⟨k, c k⟩) (w ⟨k, i⟩ / w ⟨k, c k⟩) := by
    intro k i
    obtain ⟨r, hr, hw⟩ := (hz.2 k (c k) (hc k)).2 i
    rwa [hw, mul_div_assoc, div_self (hc k).ne_zero, _root_.mul_one]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval_map, algebraMap_int_eq, eval₂_div_lemma_9 hp, eval₂_div_lemma_9 hp]
  apply valAt_sum_lemma_6 h0
  intro m _
  apply valAt_mul_lemma_2 (valAt_intCast_lemma_13 h0 _)
  apply valAt_prod_lemma_7 h0
  intro k _
  apply valAt_prod_lemma_7 h0
  intro i _
  exact valAt_pow_lemma_8 h0 (hr k i) _
private theorem valAt_of_isValueAt_lemma_11 {z : Spec (CommRingCat.of ℂ) ⟶ X} {w : (Σ k, J k) → ℂ}
    (hz : CoordsAt ξ y z w) (h0 : genPt ξ ⤳ centre z) {f : Ω} {d : K → ℕ} {g p : MRing J}
    (hg : IsMultiHomog g d) (hp : IsMultiHomog p d) (hyp : MvPolynomial.aeval y p ≠ 0)
    (hgf : MvPolynomial.aeval y g = f * MvPolynomial.aeval y p)
    (hwp : MvPolynomial.eval w (MvPolynomial.map (Int.castRingHom ℂ) p) ≠ 0) :
    ValAt ξ z f (MvPolynomial.eval w (MvPolynomial.map (Int.castRingHom ℂ) g) /
      MvPolynomial.eval w (MvPolynomial.map (Int.castRingHom ℂ) p)) := by
  choose c hc using hz.1
  have hyc : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => (hz.2 k (c k) (hc k)).1
  have hD : ∏ k, y ⟨k, c k⟩ ^ d k ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hyc k)
  have hDw : ∏ k, w ⟨k, c k⟩ ^ d k ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hc k).ne_zero
  have e1 : f = (MvPolynomial.aeval y g / ∏ k, y ⟨k, c k⟩ ^ d k) *
      (MvPolynomial.aeval y p / ∏ k, y ⟨k, c k⟩ ^ d k)⁻¹ := by
    rw [hgf]
    field_simp
  have e2 : MvPolynomial.eval w (MvPolynomial.map (Int.castRingHom ℂ) g) /
      MvPolynomial.eval w (MvPolynomial.map (Int.castRingHom ℂ) p) =
      (MvPolynomial.eval w (MvPolynomial.map (Int.castRingHom ℂ) g) / ∏ k, w ⟨k, c k⟩ ^ d k) *
      (MvPolynomial.eval w (MvPolynomial.map (Int.castRingHom ℂ) p) / ∏ k, w ⟨k, c k⟩ ^ d k)⁻¹ := by
    field_simp
  rw [e1, e2]
  exact valAt_mul_lemma_2 (valAt_ratio_lemma_10 hz h0 c hc hg)
    (valAt_inv_lemma_4 (valAt_ratio_lemma_10 hz h0 c hc hp) (div_ne_zero hwp hDw))
end Pt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ} {Ω : Type} [Field Ω]
  [CharZero Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
end AnalyticReference.An
end
end

set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open Filter Topology
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
namespace AnalyticReference.An
theorem _root_.solution (hT : CoordTie ℤ ξ (segreCoord y)) (hall : ∀ q : X, genPt ξ ⤳ q) {n : ℕ}
    {gm : (Fin n → ℂ) → (Σ k, J k) → ℂ} (hq : ∀ q, AnalyticAt ℂ (fun t => gm t q) 0)
    {z₀ : Spec (CommRingCat.of ℂ) ⟶ X} (hz : CoordsAt ξ y z₀ (gm 0)) {a : Ω} {v₀ : ℂ} (hv : ValAt ξ z₀ a v₀) :
    ∃ F : (Fin n → ℂ) → ℂ, AnalyticAt ℂ F 0 ∧ F 0 = v₀ ∧
      ∀ᶠ t in 𝓝 (0 : Fin n → ℂ), ∀ z : Spec (CommRingCat.of ℂ) ⟶ X, CoordsAt ξ y z (gm t) → ValAt ξ z a (F t) := by
  have h0 : genPt ξ ⤳ centre z₀ := hall _
  obtain ⟨m, hm⟩ : ∃ m : ℤ, v₀ + (m : ℂ) ≠ 0 := by
    by_cases h1 : v₀ + 1 = 0
    · refine ⟨0, ?_⟩
      intro h2
      simp only [Int.cast_zero, add_zero] at h2
      rw [h2] at h1
      norm_num at h1
    · exact ⟨1, by simpa using h1⟩
  have hv' : ValAt ξ z₀ (a + m) (v₀ + m) := valAt_add_lemma_12 hv (valAt_intCast_lemma_13 h0 m)
  obtain ⟨h0', hu⟩ := unitAt_of_valAt_lemma_5 hv' hm
  obtain ⟨cc, hcc⟩ := hT.cover ⟨centre z₀, h0'⟩
  obtain ⟨-, v, ⟨d, g, p, hg, hp, hyp, hgf, hwp, rfl⟩, -⟩ :=
    ChartFrames.inFrameDomain_of_unitAt hT hz h0' hcc hu
  have hv0 := valAt_unique_lemma hT.gen (valAt_of_isValueAt_lemma_11 hz h0' hg hp hyp hgf hwp) hv'
  have hA := (analyticAt_eval hq g).div (analyticAt_eval hq p) hwp
  refine ⟨fun t => MvPolynomial.eval (gm t) (MvPolynomial.map (Int.castRingHom ℂ) g) /
      MvPolynomial.eval (gm t) (MvPolynomial.map (Int.castRingHom ℂ) p) - m, hA.sub analyticAt_const, ?_, ?_⟩
  · show _ - _ = _
    rw [hv0]
    ring
  · filter_upwards [(analyticAt_eval hq p).continuousAt.eventually_ne hwp] with t ht z hzt
    have h5 := valAt_sub_lemma_3 (valAt_of_isValueAt_lemma_11 hzt (hall _) hg hp hyp hgf ht) (valAt_intCast_lemma_13 (hall _) m)
    rwa [add_sub_cancel_right] at h5
end AnalyticReference.An
