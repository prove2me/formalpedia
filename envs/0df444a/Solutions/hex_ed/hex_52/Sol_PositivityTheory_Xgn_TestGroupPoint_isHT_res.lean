-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.isHT_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:51:32.463798+00:00
-- url     : https://prove2.me/submissions/e3139c21-aaed-4815-a79b-510f44fab34a

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_81.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExtTensor
import Definitions.hex_25.hex_07.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatBcTors
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_1b.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegular
import Definitions.hex_6a.hex_20.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValAtSpecMap
import Theorems.hex_97.hex_27.Thm_P2M_PositivityTheory_Xgn_TestGroupPoint_valAt_spec_map__e2eab4c404e6
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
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
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj


section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.Num.FamEx
noncomputable section
namespace PositivityTheory.Xgn.TestGroupPoint
section Der
variable {R RC C N W : Type} [CommRing R] [IsDomain R] [CommRing RC] [IsDomain RC] [Field C] [Algebra R RC]
  [Algebra RC C] [AddCommGroup N] [Finite N] [AddCommGroup W] [Module RC W] [Module R W] [IsScalarTower R RC W]
end Der
section Cot
variable {R T W : Type} [CommRing R] [CommGroup T] [AddCommGroup W] [Module R W]
end Cot
private theorem valAt_top_lemma {B : Type} [CommRing B] {X : Scheme} (f : Spec (CommRingCat.of B) ⟶ X)
    (h : ⊤ ≤ f ⁻¹ᵁ ⊤) (s : Γ(X, ⊤)) :
    valAt f ⊤ h s = (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom (f.appTop.hom s) := by
  unfold valAt
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl
private theorem valAt_comp_lemma_2 {B : Type} [CommRing B] {X Y : Scheme} (f : Spec (CommRingCat.of B) ⟶ Y)
    (g : Y ⟶ X) (h : ⊤ ≤ (f ≫ g) ⁻¹ᵁ ⊤) (h' : ⊤ ≤ f ⁻¹ᵁ ⊤) (s : Γ(X, ⊤)) :
    valAt (f ≫ g) ⊤ h s = valAt f ⊤ h' (g.appTop.hom s) := by
  rw [valAt_top_lemma, valAt_top_lemma, Scheme.Hom.comp_appTop]
  rfl
end PositivityTheory.Xgn.TestGroupPoint
end
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.Num.FamEx
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
open PositivityTheory.HtPt.Htat
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {T₁ T₂ : Type} [CommGroup T₁] [Finite T₁] [CommGroup T₂]
    (Γ₁ : QFGroup R T₁) (Γ₂ : QFGroup R T₂) {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G]
    {x : Spec (CommRingCat.of R) ⟶ S} {N₁ N₂ : ℕ} (hN : N₁ ∣ N₂) {i₁ : Γ₁.G.left ⟶ G.left}
    {i₂ : Γ₂.G.left ⟶ G.left} (h₁ : Γ₁.IsTorsionAlong G x N₁ i₁) (h₂ : Γ₂.IsTorsionAlong G x N₂ i₂)
    {L : Type} [AddCommGroup L] [Module R L] (M : LieModel G x L) (α : T₁ →* T₂)
    (hα : ∀ t, (Γ₂.pt (α t)).left ≫ i₂ = (Γ₁.pt t).left ≫ i₁) (χ : T₂ →* Rˣ) (w : Module.Dual R L)
    (h : Γ₂.IsHT i₂ M N₂ χ w) : Γ₁.IsHT i₁ M N₁ (χ.comp α) w := by
  obtain ⟨s₂, hs₂, hv₂⟩ := h
  have hpow : ∀ {Y : Over (Spec (CommRingCat.of R))} (g : Over.mk (Y.hom ≫ x) ⟶ G),
      g ^ N₁ = 1 → g ^ N₂ = 1 := by
    intro Y g hg
    obtain ⟨k, hk⟩ := hN
    rw [hk, pow_mul, hg, one_pow]
  obtain ⟨φ, hφ⟩ := (h₂.kernel Γ₁.G (Over.homMk i₁ h₁.isOver)).1
    (hpow _ ((h₁.kernel Γ₁.G (Over.homMk i₁ h₁.isOver)).2 ⟨𝟙 _, by simp⟩))
  have hφ' : φ.left ≫ i₂ = i₁ := hφ
  refine ⟨φ.left.appTop.hom s₂, fun t => ?_, fun e => ?_⟩
  · have ht : Γ₁.pt t ≫ φ = Γ₂.pt (α t) := h₂.inj (BT.genPt R) _ _ (by
      rw [Over.comp_left, Category.assoc, hφ', hα])
    have h3 := hs₂ (α t)
    rw [← ht] at h3
    exact (valAt_comp_lemma_2 (Γ₁.pt t).left φ.left le_top le_top s₂).symm.trans h3
  · obtain ⟨v₂, hv₂a, hv₂b, hv₂c⟩ := hv₂ e
    have hle : Ideal.span {(N₂ : R)} ≤ Ideal.span {(N₁ : R)} :=
      Ideal.span_singleton_le_span_singleton.2 (Nat.cast_dvd_cast hN)
    have hr1 : (dualMap (Ideal.Quotient.mk (Ideal.span {(N₁ : R)}))).comp (algebraMap R (DualNumber R)) =
        (algebraMap (R ⧸ Ideal.span {(N₁ : R)}) (DualNumber (R ⧸ Ideal.span {(N₁ : R)}))).comp
          (Ideal.Quotient.mk (Ideal.span {(N₁ : R)})) :=
      RingHom.ext fun a => TrivSqZeroExt.ext (by simp [dualMap, TrivSqZeroExt.algebraMap_eq_inl])
        (by simp [dualMap, TrivSqZeroExt.algebraMap_eq_inl])
    have hr2 : (dualMap (Ideal.Quotient.mk (Ideal.span {(N₁ : R)}))).comp (epsMul (N₁ : R)) =
        (dualMap (Ideal.Quotient.mk (Ideal.span {(N₁ : R)}))).comp (epsMul 0) :=
      RingHom.ext fun a => TrivSqZeroExt.ext (by simp [dualMap, epsMul])
        (by
          simp [dualMap, epsMul]
          rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(N₁ : R)})) N₁, ← map_mul,
            Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          exact dvd_mul_right _ _)
    have hr3 : (dualMap (Ideal.Quotient.factor hle)).comp
        ((algebraMap (R ⧸ Ideal.span {(N₂ : R)}) (DualNumber (R ⧸ Ideal.span {(N₂ : R)}))).comp
          (Ideal.Quotient.mk (Ideal.span {(N₂ : R)}))) =
        (algebraMap (R ⧸ Ideal.span {(N₁ : R)}) (DualNumber (R ⧸ Ideal.span {(N₁ : R)}))).comp
          (Ideal.Quotient.mk (Ideal.span {(N₁ : R)})) :=
      RingHom.ext fun a => TrivSqZeroExt.ext
        (by simp [dualMap, TrivSqZeroExt.algebraMap_eq_inl, Ideal.Quotient.factor_mk])
        (by simp [dualMap, TrivSqZeroExt.algebraMap_eq_inl, Ideal.Quotient.factor_mk])
    have hr4 : (dualMap (Ideal.Quotient.factor hle)).comp
        (dualMap (Ideal.Quotient.mk (Ideal.span {(N₂ : R)}))) =
        dualMap (Ideal.Quotient.mk (Ideal.span {(N₁ : R)})) :=
      RingHom.ext fun a => TrivSqZeroExt.ext (by simp [dualMap, Ideal.Quotient.factor_mk])
        (by simp [dualMap, Ideal.Quotient.factor_mk])
    let Y : Over (Spec (CommRingCat.of R)) := Over.mk (Spec.map (CommRingCat.ofHom
      ((algebraMap (R ⧸ Ideal.span {(N₁ : R)}) (DualNumber (R ⧸ Ideal.span {(N₁ : R)}))).comp
        (Ideal.Quotient.mk (Ideal.span {(N₁ : R)})))))
    let f : Over.mk (Y.hom ≫ x) ⟶ epsAt x :=
      Over.homMk (Spec.map (CommRingCat.ofHom (dualMap (Ideal.Quotient.mk (Ideal.span {(N₁ : R)})))))
        (by
          show _ ≫ Spec.map _ ≫ x = Spec.map _ ≫ x
          rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hr1])
    have hpt0 : M.pt 0 = 1 := by
      have h0 := congrArg (· * (M.pt 0)⁻¹) (M.add 0 0)
      simp only [add_zero, mul_inv_cancel, mul_inv_cancel_right] at h0
      exact h0.symm
    have hptn : ∀ n : ℕ, M.pt (n • e) = M.pt e ^ n := by
      intro n
      induction n with
      | zero => rw [zero_smul, hpt0, pow_zero]
      | succ n ih => rw [succ_nsmul, M.add, ih, pow_succ]
    have hfz : f ≫ M.pt ((N₁ : R) • e) = f ≫ M.pt ((0 : R) • e) := by
      apply Over.OverMorphism.ext
      simp only [f, Over.homMk_left, Over.comp_left, M.smul]
      rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← CommRingCat.ofHom_comp, hr2]
    have hg : (f ≫ M.pt e) ^ N₁ = 1 := by
      rw [← comp_pow, ← hptn, ← Nat.cast_smul_eq_nsmul R, hfz, zero_smul, hpt0, comp_one]
    obtain ⟨y, hy⟩ := (h₁.kernel Y (f ≫ M.pt e)).1 hg
    have hy' : y.left ≫ i₁ =
        Spec.map (CommRingCat.ofHom (dualMap (Ideal.Quotient.mk (Ideal.span {(N₁ : R)})))) ≫ (M.pt e).left := hy
    let z : Y ⟶ Γ₂.G := Over.homMk (Spec.map (CommRingCat.ofHom (dualMap (Ideal.Quotient.factor hle))) ≫ v₂)
      (by
        show _ = Spec.map _
        rw [Category.assoc, hv₂a, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hr3])
    have hyz : y ≫ φ = z := h₂.inj Y _ _ (by
      rw [Over.comp_left, Category.assoc, hφ', hy']
      show _ = (Spec.map _ ≫ v₂) ≫ i₂
      rw [Category.assoc, hv₂b, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hr4])
    refine ⟨y.left, Over.w y, hy', ?_⟩
    refine (valAt_comp_lemma_2 y.left φ.left le_top _ s₂).symm.trans ?_
    have e2 : y.left ≫ φ.left = Spec.map (CommRingCat.ofHom (dualMap (Ideal.Quotient.factor hle))) ≫ v₂ :=
      congrArg Over.Hom.left hyz
    rw [e2, valAt_spec_map', hv₂c]
    simp [dualMap, Ideal.Quotient.factor_mk]
end PositivityTheory.Xgn.TestGroupPoint
