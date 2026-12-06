-- Prove2me | solution 1 for GlobalTheory.ArcQ.isArcFr_eq_of_overBase
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:50:50.593462+00:00
-- url     : https://prove2.me/submissions/f86904cc-5a8f-422f-8dc7-94fe738a8718

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_26.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsOpenImmersionJKPowerSeries
import Definitions.hex_9e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingThick
import Definitions.hex_d7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFramedPointUniqueAndBaseChange
import Definitions.hex_db.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcRigidityTwoModelsOfMono
import Definitions.hex_9e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFramedPointEqOfModelsOverBase
import Theorems.hex_4c.hex_5e.Thm_GlobalTheory_ArcQ_FrAgree_cast_rig
import Theorems.hex_3a.hex_c6.Thm_GlobalTheory_ArcQ_FrAgree_exists_factor
import Theorems.hex_d7.hex_ca.Thm_GlobalTheory_ArcQ_FrAgree_isoMaps_iff
import Theorems.hex_74.hex_c6.Thm_GlobalTheory_ArcQ_FrAgree_lieImg_move
import Theorems.hex_b7.hex_f0.Thm_GlobalTheory_ArcQ_FrAgree_theta_move
import Theorems.hex_a8.hex_22.Thm_GlobalTheory_ArcQ_exists_generic_lift
import Theorems.hex_25.hex_4d.Thm_GlobalTheory_ArcQ_isArcFr_unique_baseChange
import Theorems.hex_71.hex_9d.Thm_GlobalTheory_Reg_LiftUnique_cube_rig_comp
import Theorems.hex_b4.hex_8a.Thm_GlobalTheory_T_existsUnique_thetaOf_alt
import Theorems.hex_e2.hex_b2.Thm_GlobalTheory_ThetaShiftProofs_mono_j
import Theorems.hex_d0.hex_c4.Thm_GlobalTheory_arc_rigidity_two_models_of_mono
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_ad.hex_95.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mono_spMap_subtype
import Theorems.hex_69.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubCancel
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_d9.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabCancel
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace GlobalTheory.ArcQ.FrAgree
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR hiding gw
open Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
section ThetaShiftProofs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {k : Type} [Field k] {bF : c.F →+* k} {a : ArcIn Dw l (RingHom.id c.F) k bF}
  {O O' : Type} [CommRing O] [CommRing O'] {β : O →+* c.F} {β' : O' →+* c.F} {Y : Model Xo c β} {Y' : Model Xo c β'}
  {χ : Sp (PowerSeries k) ⟶ Y.X} {χ' : Sp (PowerSeries k) ⟶ Y'.X} {W : Wit Y (a.restrict β) χ}
  {W' : Wit Y' (a.restrict β') χ'} {ψ : W.t.G ≅ W'.t.G}
theorem thetaOf_move (hA : W.Agree W' ψ) (th : a.D₀.P.L.Sec) (θ' : LB.Sec W'.t.PP.L) (h : ThetaOf W' th θ') :
    ∃ (he : eSec W.t.G ≫ ψ.hom.left = 𝟙 _ ≫ eSec W'.t.G) (w : LB.Iso W.t.PP.L (W'.t.PP.L.pull ψ.hom.left))
      (θ : LB.Sec W.t.PP.L), w.IsGen ∧
      LB.Gen.Maps (LB.linCombIso w (K := PUnit) (fun _ => eSec W.t.G) (fun _ => 1)) W.t.PP.rig
        (rigPullOf ψ.hom.left (𝟙 _) he W'.t.PP.L W'.t.PP.rig) ∧ ThetaOf W th θ ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ W.t.G.left) (z : Z) j k, ψ.hom.left (r z) ∈ W'.t.PP.L.U j → r z ∈ W.t.PP.L.U k →
        gs (r ≫ ψ.hom.left) z _ (θ'.f j) = (gw w r z j k).val * gs r z _ (θ.f k) := by
  obtain ⟨-, -, -, he, wL, g, m, hlev⟩ := hA
  obtain ⟨σ', fam', θ₁', hE, h0, hσ, hθ⟩ := h
  obtain ⟨σ, fam, θ₁, hE₁, h0₁, hσ₁, H⟩ := theta_move W.P.U.toUnifPre W'.P.U.toUnifPre W.spec.1 W'.spec.1 W.w W'.w
    W.spec.2.1 W'.spec.2.1 W.e.toAddEquiv W'.e.toAddEquiv W.spec.2.2.2.2.1 W'.spec.2.2.2.2.1 ψ.hom wL g hlev th σ' fam'
    θ₁' hE h0 hσ
  obtain ⟨w, θ, g₂, m₂, hθ₂, H₂⟩ := cast_rig W.P.bundle W'.P.bundle he wL g m θ₁ hθ H
  exact ⟨he, w, θ, g₂, m₂, ⟨σ, fam, θ₁, hE₁, h0₁, hσ₁, hθ₂⟩, H₂⟩
end ThetaShiftProofs
end GlobalTheory.ArcQ.FrAgree
end
end
section
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace GlobalTheory.ArcQ.FrAgree
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR hiding gw
open Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
section ThetaShiftProofs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {k : Type} [Field k] {bF : c.F →+* k} {a : ArcIn Dw l (RingHom.id c.F) k bF}
  {O O' : Type} [CommRing O] [CommRing O'] {β : O →+* c.F} {β' : O' →+* c.F} {Y : Model Xo c β} {Y' : Model Xo c β'}
  {χ : Sp (PowerSeries k) ⟶ Y.X} {χ' : Sp (PowerSeries k) ⟶ Y'.X} {W : Wit Y (a.restrict β) χ}
  {W' : Wit Y' (a.restrict β') χ'} {ψ : W.t.G ≅ W'.t.G}
theorem isArcFr_move (hA : W.Agree W' ψ) (y₀ : Sp (FractionRing (PowerSeries k)) ⟶ Xo.XF c)
    (hy : y₀ ≫ Y.j = jK (PowerSeries k) ≫ χ) (hy' : y₀ ≫ Y'.j = jK (PowerSeries k) ≫ χ') (hj : Mono Y.j)
    (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → GtPt a.D₀ (epsR k)) (th : a.D₀.P.L.Sec)
    (hu : ∀ θ₁ θ₂, ThetaOf W th θ₁ → ThetaOf W th θ₂ → θ₁ = θ₂) (θ' : LB.Sec W'.t.PP.L) (hθ' : ThetaOf W' th θ')
    {S : Type} [CommRing S] [Algebra c.F S] (io : PowerSeries k →+* S) (y : FrPt Xo c S)
    (hio : IsUnit (io PowerSeries.X)) (h : IsArcFr W e th io y) : IsArcFr W' e th io y := by
  obtain ⟨z, t', m1, m2, φ, zj, zx, φb, φ1, φ2, hv, θ, w1, w2, σ, s1, θ2, hth, r1, r2, i1, i2, p2, hg⟩ := h
  obtain ⟨he, w, θ₁, g, m, hθ₁, Hθ⟩ := thetaOf_move hA th θ' hθ'
  obtain rfl : θ = θ₁ := hu _ _ hth hθ₁
  have hmon := hA.1
  obtain ⟨io', hio'⟩ := exists_factor io hio
  have zj' : z ≫ Y'.j = spMap io ≫ χ' := by
    have : z = spMap io' ≫ y₀ := by
      rw [← cancel_mono Y.j, zj, hio', Category.assoc, Category.assoc, hy]
    rw [this, hio', Category.assoc, Category.assoc, hy']
  obtain ⟨n₁, e₁⟩ : ∃ n₁ : SABMap t' Y'.oF.t z, m1.φ = n₁.φ ≫ Y'.m0.toSABMap.φ := by
    refine (show ∀ (x : Sp S ⟶ Xo.X) (m : SABMap t' Xo.univ.t x), z ≫ pullback.fst _ _ = x →
      ∃ n₁ : SABMap t' Y'.oF.t z, m.φ = n₁.φ ≫ Y'.m0.toSABMap.φ from ?_) _ m1 zx
    rintro _ m rfl
    exact sabCancel pullCubCancel E H _ _ _ _ _ _ _ _ Y'.m0.toSABMap m
  obtain ⟨n₂, e₂⟩ : ∃ n₂ : SABMap t' Y'.t (spMap io ≫ χ'), n₂.φ = n₁.φ ≫ Y'.m.φ := by
    rw [← zj']
    exact sabComp pullCubComp E H _ _ _ _ _ _ _ _ Y'.m n₁
  obtain ⟨m2', e₃⟩ := sabCancel pullCubCancel E H _ _ _ _ _ _ _ _ W'.m n₂
  have e₄ : m2'.φ = m2.φ ≫ ψ.hom.left := by
    apply W'.m.cart.1.hom_ext
    · rw [Category.assoc]
      exact e₃.symm.trans (e₂.trans (hA.2.2.1 _ m2.φ φ n₁.φ φ2.symm (φ1.trans e₁)
        (φb.trans n₁.cart.1.w.symm)).symm)
    · rw [Category.assoc, Over.w ψ.hom]
      exact m2'.cart.1.w.trans m2.cart.1.w.symm
  obtain ⟨w2', r2', T⟩ := GlobalTheory.Reg.LiftUnique.cube_rig_comp (CubeMap.ofHom ψ.hom) m2.cm m2'.cm e₄
    (by rw [m2'.base, m2.base]; exact (Category.comp_id _).symm) _ _ _ w w2 ⟨g, m⟩ r2
  refine ⟨z, t', m1, m2', n₁.φ, zj', zx, n₁.cart.1.w, e₁.symm, e₂.symm.trans e₃, fun τ i => ?_,
    θ', w1, w2', σ, s1, thfPull _ m2'.φ θ', hθ', r1, r2', i1, ?_, fun _ _ => rfl, hg⟩
  · obtain ⟨v, u', a₁, a₂, a₃, a₄⟩ := hv τ i
    refine ⟨v ≫ ψ.hom, u', lieImg_move hA _ v a₁, a₂, ?_, a₄⟩
    rw [e₄, ← Category.assoc, a₃, Category.assoc, Over.comp_left]
  · refine (isoMaps_iff w2' σ _).2 fun Z r z j i hj hi =>
      (gs_appLE m2'.φ _ _ _ r z (mem_pull.2 hj) _).trans ?_
    obtain ⟨q, hq⟩ := exists_chart W.t.PP.isLB (m2.φ (r z))
    have le : (W.t.PP.L.pull m2.φ).U (fun _ => q) ≤ m2.φ ⁻¹ᵁ W.t.PP.L.U q := fun _ hx => mem_pull.1 hx
    have b := (isoMaps_iff w2 σ θ2).1 i2 Z r z q i hq hi
    rw [p2 (fun _ => q) le] at b
    have b' := (gs_appLE m2.φ _ _ le r z (mem_pull.2 hq) _).symm.trans b
    have hm : ψ.hom.left ((r ≫ m2.φ) z) ∈ W'.t.PP.L.U j :=
      (congrArg (fun f => f (r z) ∈ W'.t.PP.L.U j) e₄).mp hj
    have eg : r ≫ m2'.φ = (r ≫ m2.φ) ≫ ψ.hom.left := by rw [e₄, Category.assoc]
    refine (congrArg (fun f => gs f z _ (θ'.f j)) eg).trans ?_
    rw [Hθ Z (r ≫ m2.φ) z j q hm hq, b', T Z r z j q i hj hq hi, Units.val_mul, _root_.mul_assoc]
    rfl
end ThetaShiftProofs
end GlobalTheory.ArcQ.FrAgree
end
end
section
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace GlobalTheory.ArcQ
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
theorem isArcFr_of_agree : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (k : Type) [Field k] (bF : c.F →+* k) (a : ArcIn Dw l (RingHom.id c.F) k bF) (O O' : Type) [CommRing O] [CommRing O'] (β : O →+* c.F) (β' : O' →+* c.F) (Y : Model Xo c β) (Y' : Model Xo c β') (χ : Sp (PowerSeries k) ⟶ Y.X) (χ' : Sp (PowerSeries k) ⟶ Y'.X) (W : Wit Y (a.restrict β) χ) (W' : Wit Y' (a.restrict β') χ') (ψ : W.t.G ≅ W'.t.G), W.Agree W' ψ → ∀ y₀ : Sp (FractionRing (PowerSeries k)) ⟶ Xo.XF c, y₀ ≫ Y.j = Out.jK (PowerSeries k) ≫ χ → y₀ ≫ Y'.j = Out.jK (PowerSeries k) ≫ χ' → Mono Y.j → ∀ (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR k)) (th : a.D₀.P.L.Sec), ThNZ th → ∀ (S : Type) [CommRing S] [Algebra c.F S] (ι : PowerSeries k →+* S) (y : FrPt Xo c S), IsUnit (ι PowerSeries.X) → IsArcFr W e th ι y → IsArcFr W' e th ι y := by
  intro hL hL2 E _ _ _ H Dw l Xo c k _ bF a O O' _ _ β β' Y Y' χ χ' W W' ψ hA y₀ hy hy' hj e th hth S _ _ ι y hι h
  obtain ⟨θ', hθ', -⟩ := (GlobalTheory.T.existsUnique_thetaOf_alt hL hL2 E H Dw l Xo c O' β' Y' k _ (a.restrict β') χ' W' th hth).1
  exact FrAgree.isArcFr_move hA y₀ hy hy' hj e th
    (fun _ _ => (GlobalTheory.T.existsUnique_thetaOf_alt hL hL2 E H Dw l Xo c O β Y k _ (a.restrict β) χ W th hth).1.unique) θ' hθ' ι y hι h
end GlobalTheory.ArcQ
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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory GlobalTheory.ArcQ
theorem solution : Out.Laws → Out.Laws2 → Out.Laws5 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (k : Type) [Field k] (bF : c.F →+* k) (a : ArcIn Dw l (RingHom.id c.F) k bF) (V V' : ValuationSubring ℂ) (Y : Model Xo c (c.V V).subtype) (Y' : Model Xo c (c.V V').subtype) (χ : Sp (PowerSeries k) ⟶ Y.X) (χ' : Sp (PowerSeries k) ⟶ Y'.X) (W : Wit Y (a.restrict (c.V V).subtype) χ) (W' : Wit Y' (a.restrict (c.V V').subtype) χ'), χ ≫ Y.s = spMap (PowerSeries.C (R := k)) ≫ spMap (bF.comp (c.V V).subtype) → χ' ≫ Y'.s = spMap (PowerSeries.C (R := k)) ≫ spMap (bF.comp (c.V V').subtype) → ∀ (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR k)) (th : a.D₀.P.L.Sec), ThNZ th → ∀ (S : Type) [CommRing S] [Algebra c.F S] [Nontrivial S] (ι : PowerSeries k →+* S) (y y' : FrPt Xo c S), IsUnit (ι PowerSeries.X) → IsArcFr W e th ι y → IsArcFr W' e th ι y' → y = y' := by
  intro h1 h2 h5 E _ _ _ H Dw l Xo c k _ bF a V V' Y Y' χ χ' W W' hχ hχ' e th hth S _ _ _ ι y y' hι hy hy'
  have hj : Mono Y.j := GlobalTheory.ThetaShiftProofs.mono_j Y (mono_spMap_subtype _)
  have hj' : Mono Y'.j := GlobalTheory.ThetaShiftProofs.mono_j Y' (mono_spMap_subtype _)
  obtain ⟨y₀, a₁, a₂⟩ := exists_generic_lift bF Y χ hχ ι hι hy.choose
    hy.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
  obtain ⟨y₀', b₁, b₂⟩ := exists_generic_lift bF Y' χ' hχ' ι hι hy'.choose
    hy'.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
  obtain ⟨rfl, hψ⟩ := GlobalTheory.arc_rigidity_two_models_of_mono h1 h2 h5 E H Dw l Xo c k bF a _ _ _ _ Y Y' χ χ' W W' y₀ y₀' a₁ b₁ a₂ b₂
  obtain ⟨ψ, hψ⟩ := hψ hj
  have hy₁ := GlobalTheory.ArcQ.isArcFr_of_agree h1 h2 E H Dw l Xo c k bF a _ _ _ _ Y Y' χ χ' W W' ψ hψ y₀ a₁ b₁ hj e th hth S ι y hι hy
  exact (GlobalTheory.ArcQ.isArcFr_unique_baseChange h1 h2 E H Dw l Xo c _ _ Y' k _ _ χ' W' e th hth S ι y' hy').1 hj' y hy₁
