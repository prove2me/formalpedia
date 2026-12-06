-- Prove2me | solution 1 for GlobalTheory.LevelRigid.halfToFullTorsion
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:57:18.809363+00:00
-- url     : https://prove2.me/submissions/e3a6a2ac-b96d-4e96-a934-ffaf11f295d9

import Mathlib
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_20.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_RigidAndInjective
import Definitions.hex_70.hex_fd.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PairingIsoPullback
import Theorems.hex_aa.hex_bd.Thm_GlobalTheory_LevelRigid_exists_comparison
import Theorems.hex_b3.hex_cc.Thm_GlobalTheory_LevelRigid_pairing_act_add
import Theorems.hex_83.hex_c4.Thm_GlobalTheory_LevelRigid_pairing_act_kill
import Theorems.hex_52.hex_48.Thm_GlobalTheory_LevelRigid_pairing_act_mul
import Theorems.hex_38.hex_81.Thm_GlobalTheory_LevelRigid_pairing_nondeg
import Theorems.hex_23.hex_0d.Thm_GlobalTheory_LevelRigid_pairing_tors
import Theorems.hex_3a.hex_b5.Thm_GlobalTheory_LevelRigid_pairing_weilInv
import Theorems.hex_46.hex_e2.Thm_GlobalTheory_LevelRigid_pairing_weilTheta
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelRigid
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
theorem solution (hR : WeilAdjoint) (hW : Out.WeilSt) (hND : Out.WeilNondegSt) (hBC : Out.PolBaseChangeSt) :
    HalfToFullTorsion := by
  intro E _ _ _ H D l c k _ bF a P _ oP φ₁ φ₂ he₁ he₂ w₁ w₂ e₁ e₂ d₁ d₂ F _ _ _ hfix x hx
  letI := H.starRing
  obtain ⟨θ, wθ, -, hθm, hθφ, hθact, -, hwθ, -, -⟩ :=
    exists_comparison E H D l c k bF a P oP φ₁ φ₂ he₁ he₂ w₁ w₂ e₁ e₂ d₁ d₂
  have := hθm

  have hMk : (l.M : k) ≠ 0 := by
    have h0 : l.M ≠ 0 := by have := l.three_le; omega
    rw [← map_natCast bF]
    exact (map_ne_zero bF).2 (Nat.cast_ne_zero.mpr h0)
  have hM0 : (l.M : F) ≠ 0 := by
    have hC : (PowerSeries.C (l.M : k)) ≠ 0 := by
      intro h
      have := congrArg PowerSeries.constantCoeff h
      simp only [PowerSeries.constantCoeff_C, map_zero] at this
      exact hMk this
    have hfr : algebraMap (PowerSeries k) (FractionRing (PowerSeries k)) (PowerSeries.C (l.M : k)) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries k) (FractionRing (PowerSeries k)))).2 hC
    have e : (l.M : F) = algebraMap (FractionRing (PowerSeries k)) F
        (algebraMap (PowerSeries k) (FractionRing (PowerSeries k)) (PowerSeries.C (l.M : k))) := by
      simp
    rw [e]
    exact (map_ne_zero _).2 hfr

  have inj : ∀ y y' : Over.mk (Out.jFK (R := PowerSeries k) F ≫ Out.jK (PowerSeries k)) ⟶ P.toPre.P.A,
      y.left ≫ φ₂ = y'.left ≫ φ₂ → y = y' := fun y y' h =>
    Over.OverMorphism.ext (d₂.1.1.hom_ext h (by rw [Over.w y, Over.w y']))
  have fixMb : ∀ z : Over.mk (Out.jFK (R := PowerSeries k) F ≫ Out.jK (PowerSeries k)) ⟶ P.toPre.P.A,
      (∀ m ∈ l.Mb, z ≫ oP.onB.act m = 1) → z ≫ θ.hom = z := fun z hz =>
    inj _ _ (by rw [Over.comp_left, Category.assoc, hθφ]; exact hfix z hz)

  have h1mem : (1 : 𝓞 E) ∈ l.Mb ⊔ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) := by
    rw [l.coprime]; exact Submodule.mem_top
  obtain ⟨m1, hm1, m2, hm2, hm12⟩ := Submodule.mem_sup.mp h1mem
  have kill : ∀ z : Over.mk (Out.jFK (R := PowerSeries k) F ≫ Out.jK (PowerSeries k)) ⟶ P.toPre.P.A,
      z ^ l.M = 1 → ∀ m ∈ l.Mb, ∀ m' ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E), z ≫ oP.onB.act (m * m') = 1 := by
    intro z hz m hm m' hm'
    have hmm := Ideal.mul_mem_mul hm hm'
    rw [l.prod] at hmm
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmm
    rw [← hr]
    exact pairing_act_kill oP.onB z l.M hz r
  have hs : star m1 ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) := Ideal.mem_map_of_mem _ hm1
  have hxθ : (x ≫ θ.hom) ^ l.M = 1 := pairing_tors x θ.hom hθm l.M hx
  have hx2 : (x ≫ oP.onB.act m1) ^ l.M = 1 := pairing_tors x _ (oP.onB.hom m1) l.M hx
  have hx2θ : ((x ≫ oP.onB.act m1) ≫ θ.hom) ^ l.M = 1 := pairing_tors _ θ.hom hθm l.M hx2

  have hfix1 : (x ≫ oP.onB.act m2) ≫ θ.hom = x ≫ oP.onB.act m2 := fixMb _ fun m hm => by
    rw [← pairing_act_mul]; exact kill x hx m hm m2 hm2

  have hpair : ∀ z : Over.mk (Out.jFK (R := PowerSeries k) F ≫ Out.jK (PowerSeries k)) ⟶ P.toPre.P.A,
      z ^ l.M = 1 → Out.WeilIs P.toPre.P.A P.toPre.P.L l.M
        (((x ≫ oP.onB.act m1) ≫ θ.hom) * (x ≫ oP.onB.act m1)⁻¹) z 1 := by
    intro z hz
    have hwt : (z ≫ oP.onB.act (star m1)) ^ l.M = 1 := pairing_tors z _ (oP.onB.hom (star m1)) l.M hz
    have hwfix : (z ≫ oP.onB.act (star m1)) ≫ θ.hom = z ≫ oP.onB.act (star m1) := fixMb _ fun m hm => by
      rw [← pairing_act_mul]; exact kill z hz m hm (star m1) hs
    obtain ⟨cv, hcv, huniq⟩ := (hW _ P.toPre.P l.M _).1 x (z ≫ oP.onB.act (star m1)) hx hwt
    obtain ⟨cv', hcv', -⟩ := (hW _ P.toPre.P l.M _).1 (x ≫ θ.hom) (z ≫ oP.onB.act (star m1)) hxθ hwt
    have hcvx : Out.WeilIs P.toPre.P.A P.toPre.P.L l.M x (z ≫ oP.onB.act (star m1)) cv' :=
      pairing_weilTheta hW inferInstance P.toPre.P θ hθm wθ hwθ l.M x _ hx hwt cv' (by rw [hwfix]; exact hcv')
    have hcc : cv' = cv := huniq cv' hcvx
    rw [hcc] at hcv'
    have h1 : Out.WeilIs P.toPre.P.A P.toPre.P.L l.M ((x ≫ oP.onB.act m1) ≫ θ.hom) z cv := by
      rw [Category.assoc, hθact m1, ← Category.assoc]
      exact (hR _ P.toPre.P (𝓞 E) oP.onB l.M _ (x ≫ θ.hom) z m1 cv hxθ hz).2 hcv'
    have h2 : Out.WeilIs P.toPre.P.A P.toPre.P.L l.M (x ≫ oP.onB.act m1) z cv :=
      (hR _ P.toPre.P (𝓞 E) oP.onB l.M _ x z m1 cv hx hz).2 hcv
    have h3 := pairing_weilInv hW P.toPre.P l.M _ z hx2 hz cv h2
    have h4 := (hW _ P.toPre.P l.M _).2.1 _ _ z cv cv⁻¹ h1 h3
    rwa [mul_inv_cancel] at h4
  have hu : ((x ≫ oP.onB.act m1) ≫ θ.hom) * (x ≫ oP.onB.act m1)⁻¹ = 1 :=
    pairing_nondeg hW hND hBC P.toPre.P F _ l.M hM0 _
      (by rw [mul_pow, inv_pow, hx2θ, hx2, inv_one, _root_.one_mul]) hpair
  have hfix2 : (x ≫ oP.onB.act m1) ≫ θ.hom = x ≫ oP.onB.act m1 := mul_inv_eq_one.mp hu
  have hsplit : (x ≫ oP.onB.act m1) * (x ≫ oP.onB.act m2) = x := by
    rw [← pairing_act_add, hm12, oP.onB.map_one, Category.comp_id]
  have hθx : x ≫ θ.hom = x := by
    calc x ≫ θ.hom = ((x ≫ oP.onB.act m1) * (x ≫ oP.onB.act m2)) ≫ θ.hom := by rw [hsplit]
      _ = ((x ≫ oP.onB.act m1) ≫ θ.hom) * ((x ≫ oP.onB.act m2) ≫ θ.hom) := MonObj.mul_comp _ _ _
      _ = x := by rw [hfix1, hfix2, hsplit]
  rw [← hθφ, ← Category.assoc, ← Over.comp_left, hθx]
