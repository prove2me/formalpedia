-- Prove2me | solution 1 for GlobalTheory.ShapeNeg.Shape.cyclic_of_card_ker_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:07:28.656625+00:00
-- url     : https://prove2.me/submissions/c9482e0d-7f4e-4751-bd55-8554f3dd1414

import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_03.hex_df.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_Statement
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_a5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteCardTorsionLevelFractionRingQuot
import Definitions.hex_35.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionShapeOfTorsionCounts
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
theorem _root_.solution [Finite (IsLocalRing.ResidueField O)] {ϖ : O} (hϖ : Irreducible ϖ)
    {F : Type} [AddCommGroup F] [Module O F] [Finite F]
    (h : Nat.card (LinearMap.ker (ϖ • LinearMap.id : F →ₗ[O] F)) ≤
      Nat.card (IsLocalRing.ResidueField O)) :
    ∃ c0 : F, ∀ y : F, ∃ a : O, y = a • c0 := by
  set g : F →ₗ[O] F := ϖ • LinearMap.id with hg
  have hQ : Nat.card (F ⧸ LinearMap.range g) ≤ Nat.card (IsLocalRing.ResidueField O) := by
    have e1 := Submodule.card_eq_card_quotient_mul_card (LinearMap.range g)
    have e2 := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker g)
    have e3 := Nat.card_congr (LinearMap.quotKerEquivRange g).toEquiv
    have hr : 0 < Nat.card (LinearMap.range g) := Nat.card_pos
    rw [e3, e1, mul_comm (Nat.card (LinearMap.ker g))] at e2
    rw [Nat.eq_of_mul_eq_mul_left hr e2]
    exact h
  have hx : ∃ x : F, ∀ y : F, y ∈ Submodule.span O {x} ⊔ LinearMap.range g := by
    by_cases hs : Subsingleton (F ⧸ LinearMap.range g)
    · refine ⟨0, fun y => ?_⟩
      have : (Submodule.Quotient.mk y : F ⧸ LinearMap.range g) = 0 := Subsingleton.elim _ _
      exact Submodule.mem_sup_right ((Submodule.Quotient.mk_eq_zero _).1 this)
    · rw [not_subsingleton_iff_nontrivial] at hs
      haveI : Finite (F ⧸ LinearMap.range g) :=
        Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
      obtain ⟨xb, hxb⟩ := exists_ne (0 : F ⧸ LinearMap.range g)
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ xb
      set t := LinearMap.toSpanSingleton O (F ⧸ LinearMap.range g)
        (Submodule.Quotient.mk x) with ht
      have hker : LinearMap.ker t = IsLocalRing.maximalIdeal O := by
        symm
        apply (IsLocalRing.maximalIdeal.isMaximal O).eq_of_le
        · intro htop
          apply hxb
          have h1 : (1 : O) ∈ LinearMap.ker t := htop ▸ Submodule.mem_top
          simpa [ht] using h1
        · rw [hϖ.maximalIdeal_eq, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
            LinearMap.mem_ker, ht, LinearMap.toSpanSingleton_apply, ← Submodule.Quotient.mk_smul,
            Submodule.Quotient.mk_eq_zero]
          exact ⟨x, rfl⟩
      have hrange : LinearMap.range t = ⊤ := by
        by_contra hne
        obtain ⟨z, hz⟩ : ∃ z, z ∉ LinearMap.range t := by
          by_contra hall
          push_neg at hall
          exact hne (eq_top_iff.2 fun z _ => hall z)
        have hlt : Nat.card (LinearMap.range t) < Nat.card (F ⧸ LinearMap.range g) :=
          Finite.card_subtype_lt (p := fun w => w ∈ LinearMap.range t) hz
        have hc : Nat.card (LinearMap.range t) = Nat.card (IsLocalRing.ResidueField O) := by
          rw [← Nat.card_congr (LinearMap.quotKerEquivRange t).toEquiv, hker]
          rfl
        omega
      refine ⟨x, fun y => ?_⟩
      obtain ⟨a, ha⟩ : ∃ a, t a = Submodule.Quotient.mk y := by
        have hy : (Submodule.Quotient.mk y : F ⧸ LinearMap.range g) ∈ LinearMap.range t :=
          hrange ▸ Submodule.mem_top
        exact hy
      rw [ht, LinearMap.toSpanSingleton_apply, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.eq] at ha
      have hy : y = a • x - (a • x - y) := by abel
      rw [hy]
      exact Submodule.sub_mem _
        (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)))
        (Submodule.mem_sup_right ha)
  obtain ⟨x, hx⟩ := hx
  have hfg : (⊤ : Submodule O F).FG :=
    ⟨(Set.finite_univ (α := F)).toFinset, by simp⟩
  have hle : (⊤ : Submodule O F) ≤ Submodule.span O {x} := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot hfg (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    intro y _
    have hsub : LinearMap.range g ≤ IsLocalRing.maximalIdeal O • (⊤ : Submodule O F) := by
      rintro _ ⟨z, rfl⟩
      have hm : ϖ ∈ IsLocalRing.maximalIdeal O := by
        rw [hϖ.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self ϖ
      exact Submodule.smul_mem_smul hm Submodule.mem_top
    have hmono : Submodule.span O {x} ⊔ LinearMap.range g ≤
        Submodule.span O {x} ⊔ IsLocalRing.maximalIdeal O • (⊤ : Submodule O F) :=
      sup_le_sup_left hsub _
    exact hmono (hx y)
  refine ⟨x, fun y => ?_⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hle Submodule.mem_top)
  exact ⟨a, ha.symm⟩
end GlobalTheory.ShapeNeg.Shape
