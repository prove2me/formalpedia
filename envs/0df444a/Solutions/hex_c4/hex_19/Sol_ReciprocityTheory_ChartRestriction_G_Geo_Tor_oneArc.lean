-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.oneArc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:26:00.713234+00:00
-- url     : https://prove2.me/submissions/7fd205d2-d79d-466a-a22f-2573f42348c8

import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_58.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_exists
import Theorems.hex_00.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_unique
import Theorems.hex_ca.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocus_pullback
import Theorems.hex_92.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Model_j_s
import Theorems.hex_6c.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_dom_iff
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hC : SABCompSt) (hX : SABCancelSt) (hA : AbLocusOneSt) (hP : ProjProperSt) : OneArcSt := by
  intro E _ _ _ H D l Xo c k _ bF a O₀ O O' _ _ _ β₀ β β' b b' Yg Y Y' hb hb' hmono hD hD' χ W y hχ hy hys
  obtain ⟨f, t₁, m₁, m₂, hf, hj, hc⟩ := hD
  obtain ⟨f', t₁', m₁', m₂', hf', hj', hc'⟩ := hD'
  have := hP _ _ _ Yg.proj
  have := hP _ _ _ Y.proj
  have e₀ : spMap β₀ = spMap β ≫ spMap b := by rw [← hb, spMap_comp]
  have e₀' : spMap β₀ = spMap β' ≫ spMap b' := by rw [← hb', spMap_comp]
  obtain ⟨χg, hg₁, hg₂⟩ := val_exists Yg.s (y ≫ Yg.j) (spMap (PowerSeries.C (R := k)) ≫ spMap bF ≫ spMap β₀)
    (by rw [Category.assoc, Yg.j_s, ← Category.assoc, hys]; simp only [Category.assoc])
  have mk : ∀ {O : Type} [CommRing O] (β : O →+* c.F) (b : O₀ →+* O), spMap β₀ = spMap β ≫ spMap b →
      ∃ (χ₁ : Sp (PowerSeries k) ⟶ pullback Yg.s (spMap b)) (aF : Xo.XF c ⟶ pullback Yg.s (spMap b)),
        χ₁ ≫ pullback.fst _ _ = χg ∧ χ₁ ≫ pullback.snd _ _ = spMap (PowerSeries.C (R := k)) ≫ spMap (bF.comp β) ∧
        aF ≫ pullback.fst _ _ = Yg.j ∧ Out.jK (PowerSeries k) ≫ χ₁ = y ≫ aF := by
    intro O _ β b e
    refine ⟨pullback.lift χg (spMap (PowerSeries.C (R := k)) ≫ spMap (bF.comp β))
        (by rw [hg₂, e, spMap_comp]; simp only [Category.assoc]),
      pullback.lift Yg.j (pullback.snd _ _ ≫ spMap β) (by rw [Yg.j_s, e, Category.assoc]),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, pullback.lift_fst _ _ _, ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst, hg₁]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Category.assoc y, hys, spMap_comp]
      simp only [Category.assoc]
  obtain ⟨χ₁, aF, h1, h2, h3, h4⟩ := mk β b e₀
  obtain ⟨χ₁', aF', h1', h2', h3', h4'⟩ := mk β' b' e₀'
  have hχ₁ : χ = χ₁ ≫ f := val_unique Y.s _ _
    (by rw [← hy, ← Category.assoc, h4, Category.assoc, hj aF h3]) (by rw [hχ, Category.assoc, hf, h2])
  subst hχ₁
  obtain ⟨n₁, hn₁⟩ := hX E H _ _ _ _ _ _ _ _ m₂ W.m
  obtain ⟨ng, hng⟩ := hC E H _ _ _ _ _ _ _ _ m₁ n₁
  have cancel : ∀ (p : Sp (PowerSeries k) ⟶ Yg.X) (_ : p = χ₁' ≫ pullback.fst _ _) (n : SABMap W.t Yg.t p),
      ∃ m' : SABMap W.t t₁' χ₁', n.φ = m'.φ ≫ m₁'.φ := by
    intro p hp n; subst hp; exact hX E H _ _ _ _ _ _ _ _ m₁' n
  obtain ⟨n₁', hn₁'⟩ := cancel _ (h1.trans h1'.symm) ng
  obtain ⟨m', hm'⟩ := hC E H _ _ _ _ _ _ _ _ m₂' n₁'
  have hy' : y ≫ Y'.j = Out.jK (PowerSeries k) ≫ χ₁' ≫ f' := by
    rw [← Category.assoc, h4', Category.assoc, hj' aF' h3']

  have tr : ∀ (T : Scheme.{0}) (g : T ⟶ W.t.G.left) (g₁ : T ⟶ Y.oF.t.G.left) (g₂ : T ⟶ Y'.oF.t.G.left)
      (τ : T ⟶ Sp (FractionRing (PowerSeries k))), g ≫ W.t.G.hom = τ ≫ Out.jK (PowerSeries k) →
      g₁ ≫ Y.oF.t.G.hom = τ ≫ y → g₁ ≫ Y.m0.toSABMap.φ = g₂ ≫ Y'.m0.toSABMap.φ →
      g₁ ≫ Y.oF.t.G.hom = g₂ ≫ Y'.oF.t.G.hom → (g ≫ W.m.φ = g₁ ≫ Y.m.φ ↔ g ≫ m'.φ = g₂ ≫ Y'.m.φ) := by
    intro T g g₁ g₂ τ hg hg₁ k₀ k₁
    have w : (g₁ ≫ Y.m0.toSABMap.φ) ≫ Xo.univ.t.G.hom = (g₁ ≫ Y.oF.t.G.hom) ≫ pullback.fst _ _ := by
      rw [Category.assoc, Y.m0.toSABMap.cart.1.w, Category.assoc]
    have u₀ := Yg.m0.toSABMap.cart.1.lift_fst _ _ w
    have u₁ := Yg.m0.toSABMap.cart.1.lift_snd _ _ w
    have A := dom_iff m₁ m₂ hc aF h3 (g ≫ n₁.φ) _ g₁ u₀ u₁ (by
      rw [Category.assoc, n₁.cart.1.w, ← Category.assoc, hg, Category.assoc, h4, ← Category.assoc _ Yg.oF.t.G.hom aF, u₁,
        hg₁, Category.assoc])
    have B := dom_iff m₁' m₂' hc' aF' h3' (g ≫ n₁'.φ) _ g₂ (u₀.trans k₀) (u₁.trans k₁) (by
      rw [Category.assoc, n₁'.cart.1.w, ← Category.assoc, hg, Category.assoc, h4', ← Category.assoc _ Yg.oF.t.G.hom aF', u₁,
        hg₁, Category.assoc])
    rw [hn₁, hm', ← Category.assoc, ← Category.assoc, ← A, ← B, Category.assoc, Category.assoc, ← hng, ← hn₁']
  have : Mono Y'.j := by
    have := Y'.jQ_open
    have := hmono
    unfold Model.j; infer_instance
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := W.spec
  refine ⟨χ₁' ≫ f', ⟨W.t, m', W.P, W.φ, W.he, W.w, W.e, s1, s2, s3, s4, s5, fun F _ _ _ _ uF ha hu =>
    ⟨(s6 F uF ha hu).1, fun yF hyF n p₀ σ hσ q₀ q x e1 e2 e3 e4 => ?_⟩⟩, ?_, hy', fun x => ?_, rfl, HEq.rfl, HEq.rfl,
    HEq.rfl, HEq.rfl, fun T g g' g₁ g₂ τ hgg hg hg₁ h k₀ k₁ => ?_⟩
  · have hyF' : yF = Out.jFK (R := PowerSeries k) F ≫ y := by
      rw [← cancel_mono Y'.j, hyF, Category.assoc, hy']
    have base : (x.left ≫ W.P.U.gen.inv.left ≫ pullback.fst W.t.G.hom (Out.jK (PowerSeries k))) ≫ W.t.G.hom =
        Out.jFK (R := PowerSeries k) F ≫ Out.jK (PowerSeries k) := by
      have a₁ : W.P.U.gen.inv.left ≫ pullback.snd W.t.G.hom (Out.jK (PowerSeries k)) = W.P.A.A.hom :=
        Over.w W.P.U.gen.inv
      have a₂ : x.left ≫ W.P.A.A.hom = Out.jFK (R := PowerSeries k) F := Over.w x
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc _ (pullback.snd _ _), a₁,
        ← Category.assoc, a₂]
    have go : ∀ (σY : 𝟙_ (Over (Xo.XF c)) ⟶ Y.oF.t.G), σY.left ≫ Y.m0.toSABMap.φ = σ.left ≫ Y'.m0.toSABMap.φ →
        x.left ≫ W.P.U.gen.inv.left ≫ pullback.fst W.t.G.hom (Out.jK (PowerSeries k)) ≫ W.m.φ =
          yF ≫ σY.left ≫ Y.m.φ := by
      intro σY hσY
      have b₁ : σY.left ≫ Y.oF.t.G.hom = 𝟙 _ := Over.w σY
      have b₂ : σ.left ≫ Y'.oF.t.G.hom = 𝟙 _ := Over.w σ
      have := (tr _ _ (yF ≫ σY.left) (yF ≫ σ.left) _ base (by rw [Category.assoc, b₁, hyF']; exact Category.comp_id _)
        (by rw [Category.assoc, hσY, Category.assoc]) (by rw [Category.assoc, b₁, Category.assoc, b₂])).2
        (by simpa only [Category.assoc] using e4)
      simpa only [Category.assoc] using this
    have hyY : yF ≫ Y.j = Out.jFK (R := PowerSeries k) F ≫ Out.jK (PowerSeries k) ≫ χ₁ ≫ f := by
      rw [hyF', Category.assoc, hy]
    rcases hσ with ⟨hk, v, hv, rfl⟩ | ⟨hk, v, hvm, hv, rfl⟩
    · exact (s6 F uF ha hu).2 yF hyY n p₀ (Y.oF.etaA v) (Or.inl ⟨hk, v, hv, rfl⟩) q₀ q x e1 e2 e3
        (go _ ((Y.m0.etaA v).trans (Y'.m0.etaA v).symm))
    · exact (s6 F uF ha hu).2 yF hyY n p₀ (Y.oF.eta v) (Or.inr ⟨hk, v, hvm, hv, rfl⟩) q₀ q x e1 e2 e3
        (go _ ((Y.m0.eta v).trans (Y'.m0.eta v).symm))
  · rw [Category.assoc, hf', h2']
  · have q₁ := abLocus_pullback hA Y'.t.semi m'.cart.1 x
    have q₂ := abLocus_pullback hA Y.t.semi W.m.cart.1 x
    exact q₁.trans q₂.symm
  · have hgg' : (show T ⟶ W.t.G.left from g') = g := eq_of_heq hgg
    have q := (tr T g g₁ g₂ τ hg hg₁ k₀ k₁).1 h
    rw [← hgg'] at q
    exact q
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
