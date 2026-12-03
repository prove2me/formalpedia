-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HtLink.core_tan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:33:05.887303+00:00
-- url     : https://prove2.me/submissions/4d46552b-e748-42b1-8e3a-b4e65716e6ad

import Mathlib
import Definitions.hex_89.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateWeilOpenChart
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_df.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionExtendsFromStalkPullbackStatement
import Definitions.hex_15.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionLiftIsClosedImmersionStatement
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValuesStatement
import Definitions.hex_51.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkLoc
import Theorems.hex_ab.hex_49.Thm_GlobalTheory_CompanionTheory_HtLink_exists_denom
import Theorems.hex_0d.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_BT_QFGroup_exists_denom
import Theorems.hex_65.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_HTChart_dual_comp
import Theorems.hex_6f.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_HTChart_exists_denom
import Theorems.hex_12.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_HTChart_snd_epsMul
import Theorems.hex_dd.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_dual_alg
import Theorems.hex_77.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_dual_eps
import Theorems.hex_a2.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_snd_of_mod
import Theorems.hex_33.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_spec_comp
import Theorems.hex_5f.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_valAt_mod
import Theorems.hex_bd.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_valAt_spec
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_49.hex_da.Thm_GlobalTheory_T_lie_model_finite_base_change
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
import Theorems.hex_e5.hex_40.Thm_PositivityTheory_HtPt_Htat_Pull_valAt_spec
import Theorems.hex_b6.hex_8b.Thm_PositivityTheory_HtPt_Htat_QuotientDualMap_snd_epsMul
import Theorems.hex_56.hex_11.Thm_PositivityTheory_HtPt_Htat_StalkDivisibility_valAt_spec
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.finitePartMap_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj
attribute [local simp] P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HtLink
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.BT hiding genPt
open GlobalTheory.CompanionTheory.Ar.HTTie
open GlobalTheory.CompanionTheory.Ar.HTChart (dual_comp snd_epsMul)
namespace GlobalTheory.CompanionTheory.HtLink
theorem _root_.solution (h455 : type_of% @GlobalTheory.T.lie_model_finite_base_change) {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {G : Over X} [GrpObj G]
    [IsCommMonObj G] [Smooth G.hom] {E : Type} [AddCommGroup E] [Module Ω E]
    (M : LieModel G ξ E) {R O : Type} [CommRing R] [IsDomain R] [CommRing O] [Algebra R O]
    (S : Submonoid R) [IsLocalization S O] {T : Type} [CommGroup T] (Γ : BT.QFGroup R T)
    (i : Γ.G.left ⟶ G.left) (x : Spec (CommRingCat.of R) ⟶ X) {z : Spec (CommRingCat.of O) ⟶ X}
    (hz : Spec.map (CommRingCat.ofHom (algebraMap R O)) ≫ x = z)
    (g : O →+* Ω) (k₀ : R →+* Ω) (hk₀ : g.comp (algebraMap R O) = k₀)
    {L₀ : Type} [AddCommGroup L₀] [Module R L₀] (M₀ : LieModel G x L₀) (j : L₀ → E)
    (hj : ∀ v, (M.pt (j v)).left = Spec.map (CommRingCat.ofHom (dualMap k₀)) ≫ (M₀.pt v).left)
    (n : ℕ) (w₀ : Module.Dual R L₀) (w : Module.Dual Ω E) (hwj : ∀ v, w (j v) = k₀ (w₀ v))
    (s : Γ(Γ.G.left, ⊤))
    (hs : ∀ e : L₀, ∃ v : Spec (CommRingCat.of (DualNumber (R ⧸ Ideal.span {(n : R)}))) ⟶ Γ.G.left,
      v ≫ Γ.G.hom = Spec.map (CommRingCat.ofHom ((algebraMap (R ⧸ Ideal.span {(n : R)})
        (DualNumber (R ⧸ Ideal.span {(n : R)}))).comp (Ideal.Quotient.mk _))) ∧
      v ≫ i = Spec.map (CommRingCat.ofHom (dualMap (Ideal.Quotient.mk (Ideal.span {(n : R)})))) ≫ (M₀.pt e).left ∧
      valAt v ⊤ le_top s = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (Ideal.Quotient.mk (Ideal.span {(n : R)}) (w₀ e)))
    (W : G.left.Opens) (f : Γ(G.left, W))
    (hval : ∀ {B : Type} [CommRing B] (y : Spec (CommRingCat.of B) ⟶ Γ.G.left) (b : O →+* B),
      y ≫ Γ.G.hom = Spec.map (CommRingCat.ofHom (b.comp (algebraMap R O))) → ∀ h : ⊤ ≤ (y ≫ i) ⁻¹ᵁ W,
      valAt (y ≫ i) W h f = valAt y ⊤ le_top s)
    (e : E) (v : epsAt z ⟶ G) (hv : IsTanAt G z v)
    (he : (M.pt e).left = Spec.map (CommRingCat.ofHom (dualMap g)) ≫ v.left) :
    ∃ c : O, w e = g c ∧ ∀ h : ⊤ ≤ v.left ⁻¹ᵁ W, ∃ r : O, c = (valAt v.left W h f).snd + n * r := by
  subst hk₀
  obtain ⟨u, hu, b, hub⟩ := exists_denom h455 G S x M₀ hz v hv
  obtain ⟨U', hU⟩ := (IsLocalization.map_units O (⟨u, hu⟩ : S)).exists_right_inv
  replace hU : algebraMap R O u * U' = 1 := hU
  have hje : g (algebraMap R O u) • e = j b := M.inj (Over.OverMorphism.ext (by
    rw [M.smul, he, hj, ← dual_comp, spec_comp, Category.assoc, ← hub, ← Category.assoc, ← Category.assoc,
      ← spec_comp, ← spec_comp, dual_eps]))
  have hwe : g (algebraMap R O u) * w e = g (algebraMap R O (w₀ b)) := by
    have := congrArg w hje
    rwa [map_smul, smul_eq_mul, hwj] at this
  refine ⟨U' * algebraMap R O (w₀ b), ?_, fun h => ?_⟩
  · have h1 : g (algebraMap R O u) * g U' = 1 := by rw [← map_mul, hU, map_one]
    rw [map_mul, ← hwe]
    linear_combination (-(w e)) * h1
  · obtain ⟨v₀, h1, h2, h3⟩ := hs b
    have hIJ : Ideal.span {(n : R)} ≤ (Ideal.span {(n : O)}).comap (algebraMap R O) := by
      rw [Ideal.span_le]
      rintro _ rfl
      simpa using Ideal.mem_span_singleton_self (n : O)
    let φb : R ⧸ Ideal.span {(n : R)} →+* O ⧸ Ideal.span {(n : O)} :=
      Ideal.quotientMap (Ideal.span {(n : O)}) (algebraMap R O) hIJ
    have hφ : φb.comp (Ideal.Quotient.mk (Ideal.span {(n : R)})) =
        (Ideal.Quotient.mk (Ideal.span {(n : O)})).comp (algebraMap R O) := Ideal.quotientMap_comp_mk hIJ
    obtain ⟨vv, hvvd⟩ : ∃ vv, vv = Spec.map (CommRingCat.ofHom (dualMap φb)) ≫ v₀ := ⟨_, rfl⟩
    obtain ⟨y', hy'd⟩ : ∃ y', y' = Spec.map (CommRingCat.ofHom (GlobalTheory.CompanionTheory.Ar.epsMul (algebraMap R O u))) ≫ v.left := ⟨_, rfl⟩
    have hy' : ⊤ ≤ y' ⁻¹ᵁ W := by
      rw [hy'd]
      exact fun t _ => h (by trivial)
    have hvv : vv ≫ i = Spec.map (CommRingCat.ofHom (dualMap (Ideal.Quotient.mk (Ideal.span {(n : O)})))) ≫ y' := by
      rw [hvvd, hy'd, hub, Category.assoc, h2, ← Category.assoc, ← Category.assoc, ← spec_comp, ← spec_comp,
        dual_comp, dual_comp, hφ]
    have h2' : ⊤ ≤ (vv ≫ i) ⁻¹ᵁ W := by
      rw [hvv]
      exact fun t _ => hy' (by trivial)
    have e3 := valAt_mod y' n hvv W hy' h2' f
    have hov : vv ≫ Γ.G.hom = Spec.map (CommRingCat.ofHom (((algebraMap (O ⧸ Ideal.span {(n : O)})
        (DualNumber (O ⧸ Ideal.span {(n : O)}))).comp (Ideal.Quotient.mk _)).comp (algebraMap R O))) := by
      rw [hvvd, Category.assoc, h1, ← spec_comp, ← RingHom.comp_assoc, dual_alg, RingHom.comp_assoc, hφ,
        RingHom.comp_assoc]
    rw [hval vv _ hov] at e3
    have e4 : valAt vv ⊤ le_top s = dualMap φb (valAt v₀ ⊤ le_top s) := by
      subst hvvd
      exact valAt_spec (dualMap φb) v₀ ⊤ le_top le_top s
    have e5 : dualMap φb (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (Ideal.Quotient.mk (Ideal.span {(n : R)}) (w₀ b))) =
        TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (Ideal.Quotient.mk (Ideal.span {(n : O)}) (algebraMap R O (w₀ b))) := by
      have := RingHom.congr_fun hφ (w₀ b)
      simp only [RingHom.comp_apply] at this
      ext <;> simp [dualMap, this]
    rw [e4, h3, e5] at e3
    obtain ⟨r, hr⟩ := snd_of_mod n _ _ e3
    have e6 : valAt y' W hy' f = GlobalTheory.CompanionTheory.Ar.epsMul (algebraMap R O u) (valAt v.left W h f) := by
      subst hy'd
      exact valAt_spec (GlobalTheory.CompanionTheory.Ar.epsMul (algebraMap R O u)) v.left W h hy' f
    refine ⟨U' * r, ?_⟩
    rw [hr, e6, snd_epsMul]
    linear_combination (valAt v.left W h f).snd * hU
end GlobalTheory.CompanionTheory.HtLink
