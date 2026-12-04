-- Prove2me | solution 1 for GlobalTheory.levelPt_of_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:28:48.833592+00:00
-- url     : https://prove2.me/submissions/beb7ff7e-01fe-4922-8c14-968f147072e1

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_f5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MemThetaShiftZero
import Definitions.hex_9e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPtsEquiv
import Definitions.hex_2c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValTranslate
import Definitions.hex_63.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValMulGenVal
import Definitions.hex_ac.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValEqMulSvalSig
import Definitions.hex_91.hex_37.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LevelPointsOfArcEqPeriodDivLevel
import Theorems.hex_8a.hex_93.Thm_GlobalTheory_LevelRatio_exists_closure
import Theorems.hex_76.hex_7f.Thm_GlobalTheory_LevelRatio_qkExt_comp
import Theorems.hex_ca.hex_ba.Thm_GlobalTheory_LevelRatio_exists_chart_heq
import Theorems.hex_76.hex_ee.Thm_GlobalTheory_LevelRatio_epi_spMap_field
import Theorems.hex_3e.hex_ba.Thm_GlobalTheory_LevelRatio_map_single_one
import Theorems.hex_74.hex_75.Thm_GlobalTheory_LevelRatio_exists_integral
import Theorems.hex_1b.hex_08.Thm_GlobalTheory_LevelRatio_exists_heq_constFam
import Theorems.hex_87.hex_3b.Thm_GlobalTheory_LevelRatio_sval_shift
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_91.hex_41.Thm_GlobalTheory_ArcThetaSpaces_sections_theta
import Theorems.hex_13.hex_00.Thm_GlobalTheory_ArcTransport_exists_transport
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_a9.hex_c6.Thm_GlobalTheory_FormalValue_top_le_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_60.hex_58.Thm_GlobalTheory_LevelRatio_cross_secVal
import Theorems.hex_1e.hex_14.Thm_GlobalTheory_LevelRatio_exists_ptsEquiv
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_1c.hex_2b.Thm_GlobalTheory_ThetaTranslate_exists_isPhiTranslate
import Theorems.hex_89.hex_47.Thm_GlobalTheory_ThetaTranslate_exists_normalisation
import Theorems.hex_fb.hex_20.Thm_GlobalTheory_ThetaTranslate_exists_transport
import Theorems.hex_2d.hex_f6.Thm_GlobalTheory_ThetaTranslate_toF_surjective_self
import Theorems.hex_cc.hex_aa.Thm_GlobalTheory_TorusExt_existsUnique_qkExt
import Theorems.hex_78.hex_d1.Thm_GlobalTheory_TranslateShift_fn_translate
import Theorems.hex_9b.hex_6e.Thm_GlobalTheory_phiRel_transport_constFam
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_c3.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_TF_hom
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_e1.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_mem
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.ConstFam GlobalTheory.ThetaTranslate GlobalTheory.LevelRatio
set_option maxHeartbeats 800000
namespace GlobalTheory
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)] (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] (b : O →+* ℂ) (a : ArcIn D l β ℂ b) (χ : Sp ℂ⟦X⟧ ⟶ Y.X) (W : ArcWit Y a (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := ℂ)) PowerSeries.X χ) (Λ : GtAn a) (Ξ : ConstPts W Λ) (Φ : GenPts Λ.A W.t gen) (yF : Sp ℂ⸨X⸩ ⟶ Xo.XF c) (k : ℕ) (p₀ : Out.QkPt a.D₀ (FractionRing ℂ) k) (ξ : 𝟙_ (Over (Xo.XF c)) ⟶ Y.oF.t.G) (la : Λ.A.La) (p : Over.mk gen ⟶ W.t.G), Ξ.IsGen Φ → yF ≫ Y.j = gen ≫ χ → ((k = l.A ∧ ∃ v, HEq p₀ (a.etaA v) ∧ ξ = Y.oF.etaA v) ∨ (k = l.M ∧ ∃ v ∈ idealPart D l, HEq p₀ (a.eta v) ∧ ξ = Y.oF.eta v)) → Λ.Rep k p₀ la → p.left ≫ W.m.φ = yF ≫ ξ.left ≫ Y.m.φ → Φ.LevelPt k p la := by
  intro hL hL2 E _ _ _ H _ D l Xo c O _ β Y _ _ b a χ W Λ Ξ Φ yF k p₀ ξ la p hΦ hyF hlev hrep hp
  have hG := hL.globalFns
  have hkM : 1 ≤ k ∧ k ∣ l.M' := by
    rcases hlev with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨l.A_pos, Nat.dvd_lcm_right _ _⟩
    · exact ⟨le_trans (by norm_num) l.three_le, Nat.dvd_lcm_left _ _⟩
  obtain ⟨hk, hkM⟩ := hkM
  haveI : NeZero k := ⟨Nat.one_le_iff_ne_zero.1 hk⟩
  have hdv : ∀ y z, (k : ℤ) ∣ a.be y z := fun y z =>
    ((Int.natCast_dvd_natCast.2 hkM).mul_left 2).trans (a.be_dvd y z)
  have hd : ∀ α, (k : ℤ) ∣ Λ.A.be la.y α := fun α => by rw [Λ.be_eq]; exact hdv _ _
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := W.spec
  have hW : WitData a W.P.D W.P.oD W.φ W.he W.w W.e :=
    ⟨s1, s2, s3, s4, s5, fun F _ _ _ _ uF h₁ h₂ => (s6 F uF h₁ h₂).1⟩
  obtain ⟨F, _, _, _, i, hi⟩ := exists_closure
  let f : ℂ →+* F := constF ℂ F
  letI : Algebra (FractionRing ℂ) F := (f.comp (algebraMap (FractionRing ℂ) ℂ)).toAlgebra
  have hF : ∀ x, algebraMap (FractionRing ℂ) F (algebraMap ℂ _ x) = constF ℂ F x := fun x =>
    congrArg f (IsScalarTower.algebraMap_apply ℂ (FractionRing ℂ) ℂ x).symm
  obtain ⟨q₁, hq₁, -⟩ := TorusExt.existsUnique_qkExt a.bimult (algebraMap (FractionRing ℂ) ℂ) (RingHom.comp_id _) p₀
  obtain ⟨q, hq, -⟩ := TorusExt.existsUnique_qkExt a.bimult f rfl q₁
  obtain ⟨hy₁, hg₁⟩ := hrep q₁ hq₁
  obtain ⟨pp, hppy, hpp⟩ := ThetaTranslate.exists_transport hW hF hG q (hdv q.y)
  have hbase : spMap i ≫ gen = jFK (R := ℂ⟦X⟧) F ≫ jK ℂ⟦X⟧ := by
    refine Eq.trans ?_ (TF_hom (R := ℂ⟦X⟧) F).symm
    rw [← hi, ← Spec.map_comp]; rfl
  let ρ : TF (R := ℂ⟦X⟧) F ⟶ Over.mk gen := Over.homMk (spMap i) hbase
  obtain ⟨Ψ, hΨ⟩ := exists_ptsEquiv W.P.U.toUnifPre F
  obtain ⟨x, hx⟩ := Ψ.surjective (ρ ≫ p)
  have hxl : x.left ≫ W.P.U.gen.inv.left ≫ pullback.fst W.t.G.hom (jK ℂ⟦X⟧) = (ρ ≫ p).left := by
    rw [← hx, hΨ]
  have hA : W.P.ToA F k pp x := (s6 F _ hF rfl).2 (spMap i ≫ yF)
    (by rw [Category.assoc, hyF, ← Category.assoc, hbase, Category.assoc]) k p₀ ξ hlev q pp x
    (qkExt_comp hq₁ hq) hppy hpp (by
      rw [Category.assoc, ← hp, ← Category.assoc (spMap i), ← Category.assoc W.P.U.gen.inv.left, ← Category.assoc, hxl]
      rfl)
  obtain ⟨hpow, hcross⟩ := cross_secVal W.P.U F hG hL.kerPow hk pp x (ρ ≫ p) hA hxl
  refine ⟨?_, ⟨NeZero.ne k, hd⟩, ?_⟩
  · have := epi_spMap_field i
    refine Over.OverMorphism.ext ((cancel_epi (spMap i)).1 ?_)
    rw [← MonObj.comp_pow, ← MonObj.comp_one ρ] at hpow
    exact congrArg (fun q => q.left) hpow
  obtain ⟨v₀, hv₀⟩ := exists_normalisation (D := a.D₀) (F := ℂ) k q₁.g.b
  obtain ⟨v, hv⟩ := exists_normalisation (D := W.P.D.toPre) (F := F) k pp.g.b
  obtain ⟨κ, hκ, -, hphi⟩ := phiRel_transport_constFam hG hW F f hk q₁ q pp hq hppy hpp v₀ hv₀ v hv
  obtain ⟨κ₀, hκ₀, htr⟩ := TranslateShift.fn_translate hL hL2 E H D l c O β b a Λ k la q₁ v₀ hy₁ hg₁ hv₀
  have step : ∀ α, ∀ th ∈ Λ.A.Theta k α, ∃ (σ σ' : H0 W.P.U.LG.L k) (g g' : ∀ x, SecBMod W.P.D.toPre k x)
      (s s' : Fam W.P.D.toPre F k) (e e' : F), (∀ n, W.P.U.toUnifPre.ExpandsAt n k σ g) ∧
      (∀ n, W.P.U.toUnifPre.ExpandsAt n k σ' g') ∧
      (∀ x, famComp W.P.D.toPre F k x s = e • resF W.P.D.toPre F k x (g x)) ∧
      (∀ x, famComp W.P.D.toPre F k x s' = e' • resF W.P.D.toPre F k x (g' x)) ∧ PhiRel W.P.D.toPre F k pp v s s' ∧
      (∀ (q : Over.mk gen ⟶ W.t.G) (jL : W.P.U.LG.L.ι) (j : W.t.PP.L.ι), HEq jL j → W.P.U.LG.L.U jL = W.t.PP.L.U j →
        ⊤ ≤ q.left ⁻¹ᵁ W.t.PP.L.U j → e * FormalValue.secVal (S := F) W.P.U.toUnifPre σ (spMap i ≫ q.left) jL =
          i (ArcPts.sval (Φ.sig k α th) (fib q) j)) ∧
      ∀ (z : Λ.A.V) (jL : W.P.U.LG.L.ι) (j : W.t.PP.L.ι), HEq jL j → W.P.U.LG.L.U jL = W.t.PP.L.U j →
        ⊤ ≤ (Φ.x z).left ⁻¹ᵁ W.t.PP.L.U j → ∀ S, IsFShift Λ.A k α th la z S →
        e' * FormalValue.secVal (S := F) W.P.U.toUnifPre σ' (spMap i ≫ (Φ.x z).left) jL *
          i (HahnSeries.single 0 (Complex.exp (Λ.A.lin la z))) = κ * i (HahnSeries.single 0 κ₀ * Φ.τ z j ^ k) * i S := by
    intro α th hth
    obtain ⟨s₀, rfl, -⟩ := ((ArcThetaSpaces.sections_theta hL hL2 E H D l c O β b a Λ).1 k α hk).2 th hth
    obtain ⟨t, ht⟩ := exists_isPhiTranslate hG toF_surjective_self q₁ hv₀ (Λ.ε α) s₀
    obtain ⟨t', h₁, h₂⟩ := exists_heq_constFam hG hW F hk
      (show Λ.ε α + q₁.y = Λ.ε (α + la.y) by rw [hy₁, map_add]) t
    obtain ⟨σ, g, e, a₁, a₂, a₃⟩ := exists_integral hL hL2 hW hΦ hi hk α s₀
    obtain ⟨σ', g', e', b₁, b₂, b₃⟩ := exists_integral hL hL2 hW hΦ hi hk (α + la.y) t'
    refine ⟨σ, σ', g, g', _, _, e, κ * toF (R := ℂ⟦X⟧) F PowerSeries.X ^ (a.be q₁.y (Λ.ε α) / k) * e', a₁, b₁, a₂,
      fun x => ?_, hphi (Λ.ε α) s₀ t ht, a₃, fun z jL j c₁ c₂ c₃ S hS => ?_⟩
    · rw [map_smul, h₂, b₂, smul_smul]
    · have h₃ := congrArg i (sval_shift (Φ := Φ) hd hth κ₀ z c₃ hS)
      rw [_root_.mul_assoc _ e', b₃ _ jL j c₁ c₂ c₃, htr α s₀ t t' ht h₁, hy₁, ← Λ.be_eq, ← map_single_one hi]
      rw [map_mul, map_mul, map_mul _ _ S] at h₃
      linear_combination κ * h₃
  intro α α' th hth th' hth' z S S' j hS hS' hj
  obtain ⟨σ₁, σ₁', g₁, g₁', t₁, t₁', e₁, e₁', a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := step α th hth
  obtain ⟨σ₂, σ₂', g₂, g₂', t₂, t₂', e₂, e₂', b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := step α' th' hth'
  obtain ⟨j', hj'⟩ := exists_chart W.t.PP.isLB ((Φ.x z).left (IsLocalRing.closedPoint ℂ⸨X⸩))
  replace hj' := (top_le_iff_mem (F := ℂ⸨X⸩) (Φ.x z).left _ _).2 hj'
  obtain ⟨jL, c₁, c₂⟩ := exists_chart_heq W.P.bundle j
  obtain ⟨jL', c₁', c₂'⟩ := exists_chart_heq W.P.bundle j'
  have e₀ : (ρ ≫ Φ.x z) * (ρ ≫ p) = ρ ≫ (Φ.x z * p) := (MonObj.comp_mul _ _ _).symm
  have key := hcross v hv σ₁ σ₂ σ₁' σ₂' g₁ g₂ g₁' g₂' t₁ t₂ t₁' t₂' e₁ e₂ e₁' e₂' a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅
    (ρ ≫ Φ.x z) jL jL' (by rw [e₀, c₂]; exact FormalValue.top_le_comp hj (spMap i))
    (by rw [c₂']; exact FormalValue.top_le_comp hj' (spMap i))
  rw [e₀] at key
  change e₁ * FormalValue.secVal (S := F) W.P.U.toUnifPre σ₁ (spMap i ≫ (Φ.x z * p).left) jL *
      (e₂' * FormalValue.secVal (S := F) W.P.U.toUnifPre σ₂' (spMap i ≫ (Φ.x z).left) jL') =
    e₂ * FormalValue.secVal (S := F) W.P.U.toUnifPre σ₂ (spMap i ≫ (Φ.x z * p).left) jL *
      (e₁' * FormalValue.secVal (S := F) W.P.U.toUnifPre σ₁' (spMap i ≫ (Φ.x z).left) jL') at key
  rw [a₆ _ jL j c₁ c₂ hj, b₆ _ jL j c₁ c₂ hj] at key
  have d₁ := a₇ z jL' j' c₁' c₂' hj' S hS
  have d₂ := b₇ z jL' j' c₁' c₂' hj' S' hS'
  have hne : κ * i (HahnSeries.single 0 κ₀ * Φ.τ z j' ^ k) ≠ 0 :=
    mul_ne_zero hκ ((map_ne_zero i).2 (mul_ne_zero (HahnSeries.single_ne_zero hκ₀)
      (pow_ne_zero _ ((Φ.frm z).1 j' hj').ne_zero)))
  refine i.injective (mul_left_cancel₀ hne ?_)
  rw [map_mul i _ S', map_mul i _ S]
  linear_combination i (HahnSeries.single 0 (Complex.exp (Λ.A.lin la z))) * key -
    i (ArcPts.sval (Φ.sig k α th) (fib (Φ.x z * p)) j) * d₂ + i (ArcPts.sval (Φ.sig k α' th') (fib (Φ.x z * p)) j) * d₁
end GlobalTheory
