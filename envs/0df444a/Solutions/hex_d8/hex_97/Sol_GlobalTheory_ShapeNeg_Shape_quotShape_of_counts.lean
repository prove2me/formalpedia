-- Prove2me | solution 1 for GlobalTheory.ShapeNeg.Shape.quotShape_of_counts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:25:58.619219+00:00
-- url     : https://prove2.me/submissions/d74f3b75-799a-4e6b-a9ec-87d6377c4894

import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_03.hex_df.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_Statement
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_a5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteCardTorsionLevelFractionRingQuot
import Definitions.hex_35.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionShapeOfTorsionCounts
import Theorems.hex_35.hex_27.Thm_GlobalTheory_ShapeNeg_Shape_card_ker_prod
import Theorems.hex_d9.hex_95.Thm_GlobalTheory_ShapeNeg_Shape_cyclic_of_card_ker_le
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply



set_option autoImplicit false
open ReciprocityTheory.Gal
noncomputable section
open GlobalTheory GlobalTheory.ShapeNeg GlobalTheory.ShapeNeg.Shape
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GlobalTheory.ShapeNeg.Shape
theorem _root_.solution : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)]
    {ϖ : O}, Irreducible ϖ → ∀ {X : Type} [AddCommGroup X] [Module O X] (Hc : Submodule O X) (d a : ℕ)
    {F : Type} [AddCommGroup F] [Module O F] [Finite F], (Hc ≃ₗ[O] (Fin a → Formalism.NG.KO O) × F) →
    (∃ C : ℕ, ∀ n : ℕ, 0 < n →
      Nat.card (IsLocalRing.ResidueField O) ^ (n * d) ≤ Nat.card (LinearMap.ker (ϖ ^ n • LinearMap.id : Hc →ₗ[O] Hc)) ∧
      Nat.card (LinearMap.ker (ϖ ^ n • LinearMap.id : Hc →ₗ[O] Hc)) ≤ C * Nat.card (IsLocalRing.ResidueField O) ^ (n * d)) →
    Nat.card (LinearMap.ker (ϖ ^ 1 • LinearMap.id : Hc →ₗ[O] Hc)) ≤ Nat.card (IsLocalRing.ResidueField O) ^ (d + 1) →
    Formalism.RepresentationBoundsCohomology.JT.QuotShape Hc ⊥ d := by
  intro O _ _ _ _ ϖ hϖ X _ _ Hc d a F _ _ _ φ hC h1
  have hq : 2 ≤ Nat.card (IsLocalRing.ResidueField O) := Finite.one_lt_card
  have hcard := card_ker_prod hϖ φ
  have hF1 : ∀ n : ℕ, 1 ≤ Nat.card (LinearMap.ker (ϖ ^ n • LinearMap.id : F →ₗ[O] F)) :=
    fun n => Nat.card_pos
  have hFle : ∀ n : ℕ, Nat.card (LinearMap.ker (ϖ ^ n • LinearMap.id : F →ₗ[O] F)) ≤ Nat.card F :=
    fun n => Nat.card_le_card_of_injective _ Subtype.val_injective
  obtain ⟨C, hC⟩ := hC
  have hlt : ∀ m : ℕ, m < Nat.card (IsLocalRing.ResidueField O) ^ m := fun m =>
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hq m)
  have had : a = d := by
    rcases lt_trichotomy a d with h | h | h
    · exfalso
      have hn := (hC (Nat.card F + 1) (Nat.succ_pos _)).1
      rw [hcard] at hn
      set q := Nat.card (IsLocalRing.ResidueField O)
      set n := Nat.card F + 1
      have h2 : (q ^ n) ^ a * q ^ n ≤ q ^ (n * d) := by
        rw [← pow_succ, ← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left n h)
      have hpos : 0 < (q ^ n) ^ a := by positivity
      have h3 : (q ^ n) ^ a * q ^ n ≤ (q ^ n) ^ a * Nat.card F :=
        h2.trans (hn.trans (Nat.mul_le_mul_left _ (hFle n)))
      have h4 := Nat.le_of_mul_le_mul_left h3 hpos
      have h5 := hlt n
      omega
    · exact h
    · exfalso
      have hn := (hC (C + 1) (Nat.succ_pos _)).2
      rw [hcard] at hn
      set q := Nat.card (IsLocalRing.ResidueField O)
      set n := C + 1
      have h2 : q ^ (n * d) * q ^ n ≤ (q ^ n) ^ a := by
        rw [← pow_add, ← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by nlinarith)
      have h3 : (q ^ n) ^ a ≤ (q ^ n) ^ a * Nat.card (LinearMap.ker (ϖ ^ n • LinearMap.id : F →ₗ[O] F)) :=
        Nat.le_mul_of_pos_right _ (hF1 n)
      have hpos : 0 < q ^ (n * d) := by positivity
      have h4 : q ^ (n * d) * q ^ n ≤ q ^ (n * d) * C := by
        rw [mul_comm (q ^ (n * d)) C]; exact h2.trans (h3.trans hn)
      have h5 := Nat.le_of_mul_le_mul_left h4 hpos
      have h6 := hlt n
      omega
  subst had
  have hsoc : Nat.card (LinearMap.ker (ϖ • LinearMap.id : F →ₗ[O] F)) ≤
      Nat.card (IsLocalRing.ResidueField O) := by
    have h1' := h1
    rw [hcard 1] at h1'
    simp only [pow_one] at h1'
    rw [pow_succ] at h1'
    have hpos : 0 < Nat.card (IsLocalRing.ResidueField O) ^ a := by positivity
    have := Nat.le_of_mul_le_mul_left h1' hpos
    exact this
  obtain ⟨c0, hc0⟩ := cyclic_of_card_ker_le hϖ hsoc
  have hbot : (⊥ : Submodule O X).comap Hc.subtype = ⊥ := by
    rw [Submodule.comap_bot, Submodule.ker_subtype]
  let e0 : (Hc ⧸ (⊥ : Submodule O X).comap Hc.subtype) ≃ₗ[O] Hc :=
    Submodule.quotEquivOfEqBot _ hbot
  let ι : (Fin a → Formalism.NG.KO O) →ₗ[O] (Hc ⧸ (⊥ : Submodule O X).comap Hc.subtype) :=
    e0.symm.toLinearMap ∘ₗ φ.symm.toLinearMap ∘ₗ LinearMap.inl O _ F
  let π : (Hc ⧸ (⊥ : Submodule O X).comap Hc.subtype) →ₗ[O] F :=
    LinearMap.snd O _ F ∘ₗ φ.toLinearMap ∘ₗ e0.toLinearMap
  refine ⟨F, inferInstance, inferInstance, ι, π, ?_, ?_, c0, hc0⟩
  · intro u v huv
    have := congrArg (fun z => (φ (e0 z)).1) huv
    simpa only [ι, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearMap.inl_apply] using this
  · intro y
    constructor
    · intro hy
      refine ⟨(φ (e0 y)).1, ?_⟩
      apply e0.injective
      apply φ.injective
      simp only [π, LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply,
        LinearEquiv.coe_coe] at hy
      simp only [ι, LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      exact Prod.ext rfl hy.symm
    · rintro ⟨u, rfl⟩
      simp only [ι, π, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, LinearMap.inl_apply, LinearMap.snd_apply]
end GlobalTheory.ShapeNeg.Shape
