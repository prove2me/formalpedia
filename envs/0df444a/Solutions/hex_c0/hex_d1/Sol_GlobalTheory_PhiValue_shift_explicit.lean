-- Prove2me | solution 1 for GlobalTheory.PhiValue.shift_explicit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:39:32.50667+00:00
-- url     : https://prove2.me/submissions/d18725c9-74f8-424f-bf94-22be4c75aa5a

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_2b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValueAtZeroOfSectionValue
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_9a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_exists_ratio
import Theorems.hex_d4.hex_c7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_gen_uO
import Theorems.hex_24.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_jO_trO
import Theorems.hex_3a.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_liftO_unique
import Theorems.hex_00.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_trO_mul
import Theorems.hex_a4.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_trO_one
import Theorems.hex_72.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_v_inv_coe
import Theorems.hex_d3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_vge_moveO
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_21.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_y
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_e3.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_constBF_eq
import Theorems.hex_0c.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_constBF_mul
import Theorems.hex_9b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_local
import Theorems.hex_42.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gen_phi
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_fe.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_fst
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_54.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_H1_trPt_mul
import Theorems.hex_86.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_H1_trPt_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PhiValue
open ReciprocityTheory.ChartRestriction.G.DVR.TWM ReciprocityTheory.ChartRestriction.G.DVR.TWO ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation ReciprocityTheory.ChartRestriction.G.DVR.QForm ReciprocityTheory.ChartRestriction.G.DVR.PeriodicValuation
namespace GlobalTheory.PhiValue
theorem _root_.solution (hG : GlobalFnsSt) (hTW : TwistBCSpanStatement) (hVR : VRatioGtStatement)
    (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (ϖ : V) (hϖ : Irreducible ϖ)
    (D : DegData V (maximalIdeal V)) (Q : D.toPre.X → ℤ) (hQ : IsQ D.toPre ϖ Q)
    (F : Type) [Field F] [Algebra (FractionRing V) F] (v : AddValuation F (WithTop ℚ)) (hv : ValOver ϖ F v)
    (k : ℕ) (hk : 1 ≤ k) (p : QkPt D.toPre F k)
    (w : LB.Gen (LB.LinComb D.toPre.P.L (DegPre.lineφ D.toPre F p.g.b) (DegPre.lineε k))) (hw : w.IsGen)
    (ζ : F) (hζ : ζ ≠ 0) (m : TO hϖ hv ⟶ D.toPre.P.A) (hm : ιS hϖ hv ≫ m = p.g.b)
    (W₀ : LB.Gen (LB.LinComb D.toPre.P.L (lineφO hϖ hv m) (DegPre.lineε k))) (hW₀ : W₀.IsGen)
    (lam : F) (hlam0 : lam ≠ 0)
    (hlam' : ∀ (Z : Scheme.{0}) (r : Z ⟶ (TF (R := V) F).left) (z : Z) (J), Good D.toPre.P.L z J →
      (val w r z J).val = gs r z ⊤ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom lam) *
        (val W₀ (r ≫ (ιS hϖ hv).left) z J).val)
    (qz ql : ℚ) (hqz : v ζ = (qz : WithTop ℚ)) (hql : v lam = (ql : WithTop ℚ)) :
    ∀ s t s' : Fam D.toPre F k, PhiRel D.toPre F k p w s t → Fam.IsSmul D.toPre F ζ t s' →
      ∀ r : ℚ, NuGe D Q F v k s r ↔ NuGe D Q F v k s' (r + (qz + ql - (Q p.y : ℚ) / k)) := by
  classical
  have hL := D.toPre.P.isLB
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hmy : cP D.toPre (TO hϖ hv) p.y = m ^ k := liftO_unique hϖ hv _ _ (by
    rw [comp_cP, cPoint_y, ← hm]; exact (map_pow (preHom (ιS hϖ hv)) m k).symm)
  choose G₀ hG₀ using fun α => exists_gen_of_local D.toPre.P.L hL (gtφO hϖ hv m α) DegPre.gtε
  have hg : ∀ α i, DegPre.gtφ D.toPre F p.g.b α i = (ιS hϖ hv).left ≫ gtφO hϖ hv m α i := by
    intro α i; fin_cases i
    · show (padd D.toPre.P.A (DegPre.cF D.toPre F α) p.g.b).left = (ιS hϖ hv).left ≫ (cP D.toPre _ α * m).left
      rw [← Over.comp_left, MonObj.comp_mul, comp_cP, hm]; rfl
    · show (DegPre.cF D.toPre F α).left = (ιS hϖ hv).left ≫ (cP D.toPre _ α).left
      rw [← Over.comp_left, comp_cP]; rfl
    · show p.g.b.left = (ιS hϖ hv).left ≫ m.left
      rw [← Over.comp_left, hm]
    · show (DegPre.zeroF D.toPre F).left = (ιS hϖ hv).left ≫ (1 : TO hϖ hv ⟶ D.toPre.P.A).left
      rw [← Over.comp_left, MonObj.comp_one]; rfl
  choose t ht0 ht using fun α => exists_ratio hL (p.g.s α) (p.g.isGen α)
    (LB.pullGen D.toPre.P.L _ _ (G₀ α) (ιS hϖ hv).left) (pullGen_isGen _ _ _ _ (hG₀ α) _)
    (fun U _ h => Finset.prod_congr rfl fun i _ => by rw [hg])
  have ht' : ∀ α (Z : Scheme.{0}) (r : Z ⟶ (TF (R := V) F).left) (z : Z) (J), Good D.toPre.P.L z J →
      (val (p.g.s α) r z J).val = gs r z ⊤ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom (t α)) *
        (val (G₀ α) (r ≫ (ιS hϖ hv).left) z J).val := fun α Z r z J hJ => by
    rw [ht α Z r z J hJ, val_pull hJ]
  choose q hq hkq using fun α => hVR V ϖ hϖ D Q hQ F v hv k hk p m hm α (G₀ α) (hG₀ α) (t α) (ht' α)
  choose u hu hc using fun α => (gen_phi hG p w hw α).1
  have hF : ∀ α (U : Type) [CommGroup U] (h : ((TO hϖ hv).left ⟶ D.toPre.P.A.left) → U),
      ∏ i, h (Sum.elim (gtφO hϖ hv m α) (lineφO hϖ hv m) i) ^ (Sum.elim DegPre.gtε (DegPre.lineε k) i) =
        (h (cP D.toPre _ α * m).left)⁻¹ * h (cP D.toPre _ α).left * h m.left *
          (h (1 : TO hϖ hv ⟶ D.toPre.P.A).left)⁻¹ * (h m.left ^ k)⁻¹ * h (1 : TO hϖ hv ⟶ D.toPre.P.A).left ^ k :=
    fun α U _ h => by
      rw [Fintype.prod_sum_type, Fin.prod_univ_four, Fin.prod_univ_two]
      show h (cP D.toPre _ α * m).left ^ (-1 : ℤ) * h (cP D.toPre _ α).left ^ (1 : ℤ) * h m.left ^ (1 : ℤ) *
        h (1 : TO hϖ hv ⟶ D.toPre.P.A).left ^ (-1 : ℤ) *
        (h (1 : TO hϖ hv ⟶ D.toPre.P.A).left ^ (k : ℤ) * h m.left ^ (-(k : ℤ))) = _
      simp only [zpow_neg, zpow_one, zpow_natCast]
      ac_rfl
  choose eO heO heOv using fun α => gen_uO hϖ hv k α (α + p.y) m (by rw [cPoint_add, hmy])
    (LB.mulGen D.toPre.P.L _ _ _ _ (G₀ α) W₀) (mulGen_isGen _ _ _ _ _ _ _ (hG₀ α) hW₀) (hF α)
  have hcg : ∀ α (T : Over (Spec (CommRingCat.of V))) (ρ : T ⟶ DegPre.BF D.toPre F) (z : T.left) (J),
      Good D.toPre.P.L z J → (val (u α) ρ.left z J).val =
        gs (ρ ≫ fst _ _).left z ⊤ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom (t α * lam)) *
          (val (eO α) (ρ ≫ jO hϖ hv).left z J).val := by
    intro α T ρ z J hJ
    have e₁ := (gen_phi hG p w hw α).2 (u α) (hu α) (hc α) T ρ z J hJ
    have e₂ := heOv α T (ρ ≫ jO hϖ hv) z J hJ
    have p₁ : (ρ ≫ jO hϖ hv) ≫ fst _ _ ≫ m = ρ ≫ fst _ _ ≫ p.g.b := by
      rw [Category.assoc, ← Category.assoc (jO hϖ hv), whiskerRight_fst, Category.assoc, hm]
    have p₂ : (ρ ≫ jO hϖ hv) ≫ snd _ _ = ρ ≫ DegPre.prB D.toPre F := by
      rw [Category.assoc, whiskerRight_snd]
    have p₃ : ((ρ ≫ jO hϖ hv) ≫ fst _ _).left = (ρ ≫ fst _ _).left ≫ (ιS hϖ hv).left := by
      rw [Category.assoc, whiskerRight_fst]; rfl
    rw [p₁, p₂, p₃, val_mul hJ] at e₂
    rw [e₁, e₂, uVal, val_mul hJ]
    simp only [Units.val_mul]
    rw [ht' α _ _ z J hJ, hlam' _ _ z J hJ, map_mul, gs_mul _ z ⊤ trivial]
    ring
  have hgF : ∀ (c : F) (y : (DegPre.BF D.toPre F).left),
      gs (𝟙 _) y ⊤ (gF D.toPre F c) = gs (fst (TF (R := V) F) D.toPre.P.A).left y ⊤
        ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom c) := fun c y => by
    rw [gF, RingHom.comp_apply]
    exact (gs_pull (𝟙 _) (fst (TF (R := V) F) D.toPre.P.A).left y ⊤ trivial _).trans (by rw [Category.id_comp])
  have shift : ∀ α : D.toPre.X, (Q α : ℚ) / k + (q α + ql) + qz =
      (qz + ql - (Q p.y : ℚ) / k) + (Q (α + p.y) : ℚ) / k := by
    intro α
    have h1 := hkq α
    have hq' : q α = ((Q (p.y + α) : ℚ) - Q p.y - Q α) / k := by
      rw [eq_div_iff hk0]
      simp only [bOf] at h1
      push_cast at h1
      linarith
    rw [hq', add_comm α p.y]
    ring
  intro s t' s' hst hts r
  constructor
  · intro hs χ
    obtain ⟨α, rfl⟩ : ∃ α, α + p.y = χ := ⟨χ - p.y, sub_add_cancel _ _⟩
    have h1 := vge_moveO hϖ hv hTW hk (h := (DegPre.trPt D.toPre F p.g.b).left) (H := (trO hϖ hv m).left)
      (by rw [← Over.comp_left, tr_fst])
      (by rw [← Over.comp_left, ← Over.comp_left, jO_trO hϖ hv p.g.b m hm])
      (u α) (hst α (u α) (hu α) (hc α)) (eO α) (heO α)
      (fun U _ h => by
        rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, DegPre.deltaε, zpow_neg, Finset.prod_inv_distrib, Over.comp_left,
          Category.assoc]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv]
        abel)
      (t α * lam) (fun y J hJ => by
        have e := hcg α _ (𝟙 _) y J hJ
        rw [Over.id_left, Category.id_comp, Category.id_comp] at e
        rw [e, hgF])
      (r := r + (Q α : ℚ) / k) (q := q α + ql)
      (by rw [AddValuation.map_mul, hq α, hql, ← WithTop.coe_add])
      (hs α)
    have h2 := VGe.smul h1 (q := qz) (ζ := ζ) (le_of_eq hqz.symm) (fun j => hts (α + p.y) j)
    refine VGe.mono h2 (le_of_eq ?_)
    linarith [shift α]
  · intro hs' α
    have hvi : v ζ⁻¹ = ((-qz : ℚ) : WithTop ℚ) := v_inv_coe (v := v) hζ hqz
    have h1 := VGe.smul (hs' (α + p.y)) (s' := t'.s (α + p.y)) (q := -qz) (ζ := ζ⁻¹) (le_of_eq hvi.symm) (fun j => by
      rw [hts (α + p.y) j, ← _root_.mul_assoc, ← constBF_mul, inv_mul_cancel₀ hζ, DVR.constBF_eq, map_one]
      simp [resTop])
    have hb1 : ιS hϖ hv ≫ m⁻¹ = p.g.b⁻¹ := by rw [← hm]; exact map_inv (preHom (ιS hϖ hv)) m
    have htt : DegPre.trPt D.toPre F p.g.b⁻¹ ≫ DegPre.trPt D.toPre F p.g.b = 𝟙 _ := by
      rw [H1.trPt_mul, inv_mul_cancel, H1.trPt_one]
    have hOO : trO hϖ hv m⁻¹ ≫ trO hϖ hv m = 𝟙 _ := by rw [trO_mul, inv_mul_cancel, trO_one]
    let u' := LB.pullGen D.toPre.P.L _ _ (LB.invGen D.toPre.P.L _ _ (u α)) (DegPre.trPt D.toPre F p.g.b⁻¹).left
    have hrel' : GeneratorPullback.SecRel D.toPre.P.L (DegPre.famφ D.toPre F α) (DegPre.famε k) (s.s α)
        (DegPre.famφ D.toPre F (α + p.y)) (DegPre.famε k) (t'.s (α + p.y)) (DegPre.trPt D.toPre F p.g.b⁻¹).left
        _ _ u' := by
      refine (secRel_iff hL _ _ _ _ _ _ _ _ _ u').2 fun y J hJ => ?_
      have e := (secRel_iff hL _ _ _ _ _ _ _ _ _ (u α)).1 (hst α (u α) (hu α) (hc α)) _
        (DegPre.trPt D.toPre F p.g.b⁻¹).left y J hJ
      rw [← Over.comp_left, htt, Over.id_left] at e
      rw [Category.id_comp, e, val_pull hJ, val_inv, Category.id_comp, _root_.mul_assoc, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, _root_.mul_one]
    let eO' := LB.pullGen D.toPre.P.L _ _ (LB.invGen D.toPre.P.L _ _ (eO α)) (trO hϖ hv m⁻¹).left
    have hM : ∀ {Y : Scheme.{0}} (φ : D.toPre.P.A.left ⟶ Y), (trO hϖ hv m⁻¹).left ≫ (trO hϖ hv m ≫ snd _ _).left ≫ φ =
        (snd (TO hϖ hv) D.toPre.P.A).left ≫ φ := fun φ => by
      rw [← Category.assoc, ← Over.comp_left, ← Category.assoc, hOO, Category.id_comp]
    obtain ⟨qc, hqc⟩ : ∃ qc : ℚ, v (t α * lam) = qc := ⟨q α + ql, by rw [AddValuation.map_mul, hq α, hql, ← WithTop.coe_add]⟩
    have h2 := vge_moveO hϖ hv hTW hk (h := (DegPre.trPt D.toPre F p.g.b⁻¹).left) (H := (trO hϖ hv m⁻¹).left)
      (by rw [← Over.comp_left, tr_fst])
      (by rw [← Over.comp_left, ← Over.comp_left, jO_trO hϖ hv p.g.b⁻¹ m⁻¹ hb1])
      u' hrel' eO' (pullGen_isGen _ _ _ _ (invGen_isGen _ _ _ _ (heO α)) _)
      (fun U _ h => by
        rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, DegPre.deltaε, zpow_neg, neg_neg, Finset.prod_inv_distrib, hM,
          Category.assoc]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv]
        abel)
      (t α * lam)⁻¹ (fun y J hJ => by
        have e := hcg α _ (DegPre.trPt D.toPre F p.g.b⁻¹) y J hJ
        have f1 : (DegPre.trPt D.toPre F p.g.b⁻¹ ≫ fst (TF (R := V) F) D.toPre.P.A).left =
            (fst (TF (R := V) F) D.toPre.P.A).left := by rw [tr_fst]
        have f2 : (DegPre.trPt D.toPre F p.g.b⁻¹ ≫ jO hϖ hv).left = (jO hϖ hv).left ≫ (trO hϖ hv m⁻¹).left := by
          rw [← jO_trO hϖ hv p.g.b⁻¹ m⁻¹ hb1]; rfl
        rw [f1, f2] at e
        rw [hgF, val_pull hJ, val_inv, val_pull hJ, val_inv, Category.id_comp]
        have hgg : gs (fst (TF (R := V) F) D.toPre.P.A).left y ⊤ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom (t α * lam)) *
            gs (fst (TF (R := V) F) D.toPre.P.A).left y ⊤ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom (t α * lam)⁻¹) = 1 := by
          rw [← gs_mul _ y ⊤ trivial, ← map_mul, mul_inv_cancel₀ (mul_ne_zero (ht0 α) hlam0), map_one]
          have h1 := gs_unit (fst (TF (R := V) F) D.toPre.P.A).left y ⊤ trivial 1
          rwa [Units.val_one, map_one, Units.val_one] at h1
        have hAi := Units.inv_mul (val (u α) (DegPre.trPt D.toPre F p.g.b⁻¹).left y J)
        have hEi := Units.inv_mul (val (eO α) ((jO hϖ hv).left ≫ (trO hϖ hv m⁻¹).left) y J)
        linear_combination (-(((val (u α) (DegPre.trPt D.toPre F p.g.b⁻¹).left y J)⁻¹ : _ˣ).val)) * hgg +
          (-(((val (u α) (DegPre.trPt D.toPre F p.g.b⁻¹).left y J)⁻¹ : _ˣ).val *
            gs (fst (TF (R := V) F) D.toPre.P.A).left y ⊤ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom (t α * lam)) *
            gs (fst (TF (R := V) F) D.toPre.P.A).left y ⊤ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom (t α * lam)⁻¹))) * hEi +
          (gs (fst (TF (R := V) F) D.toPre.P.A).left y ⊤ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom (t α * lam)⁻¹) *
            ((val (eO α) ((jO hϖ hv).left ≫ (trO hϖ hv m⁻¹).left) y J)⁻¹ : _ˣ).val *
            ((val (u α) (DegPre.trPt D.toPre F p.g.b⁻¹).left y J)⁻¹ : _ˣ).val) * (-1 : _) * e +
          (gs (fst (TF (R := V) F) D.toPre.P.A).left y ⊤ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom (t α * lam)⁻¹) *
            ((val (eO α) ((jO hϖ hv).left ≫ (trO hϖ hv m⁻¹).left) y J)⁻¹ : _ˣ).val) * hAi)
      (r := r + (qz + ql - (Q p.y : ℚ) / k) + (Q (α + p.y) : ℚ) / k + -qz) (q := -qc)
      (le_of_eq (v_inv_coe (v := v) (mul_ne_zero (ht0 α) hlam0) hqc).symm)
      h1
    refine VGe.mono h2 (le_of_eq ?_)
    have hqc' : qc = q α + ql := by
      have e : ((qc : ℚ) : WithTop ℚ) = ((q α + ql : ℚ) : WithTop ℚ) := by
        rw [← hqc, AddValuation.map_mul, hq α, hql, ← WithTop.coe_add]
      exact_mod_cast e
    rw [hqc']
    linarith [shift α]
end GlobalTheory.PhiValue
