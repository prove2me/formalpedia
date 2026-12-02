-- Prove2me | solution 1 for MarshallHall.goodCore_path
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:11:04.498762+00:00
-- url     : https://prove2.me/submissions/c1789281-8218-4764-b996-d07c642ddc13

import Definitions.hex_65.hex_00.Def_MarshallHall_CoreSupport
import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
import Definitions.hex_c9.hex_60.Def_MarshallHall_Completion
import Theorems.hex_18.hex_43.Thm_MarshallHall_coreCondition_tail
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_87.hex_a7.Thm_MarshallHall_actionStates_cons
import Theorems.hex_88.hex_8a.Thm_MarshallHall_actionStates_nil
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
import Theorems.hex_36.hex_a8.Thm_MarshallHall_forgetSubquiverPath_cons
import Theorems.hex_e0.hex_14.Thm_MarshallHall_forgetSubquiverPath_nil
import Theorems.hex_8b.hex_63.Thm_MarshallHall_rightMulEquiv_mk
import Theorems.hex_70.hex_59.Thm_MarshallHall_symPathHom_nil
import Theorems.hex_11.hex_62.Thm_MarshallHall_wordValue_cons
import Theorems.hex_97.hex_e2.Thm_MarshallHall_wordValue_eq_freeGroup_mk
import Theorems.hex_ac.hex_16.Thm_MarshallHall_wordValue_nil
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.actionStates_cons
attribute [local simp] MarshallHall.actionStates_nil
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.forgetSubquiverPath_cons
attribute [local simp] MarshallHall.forgetSubquiverPath_nil
attribute [local simp] MarshallHall.rightMulEquiv_mk
attribute [local simp] MarshallHall.symPathHom_nil
attribute [local simp] MarshallHall.wordValue_cons
attribute [local simp] MarshallHall.wordValue_eq_freeGroup_mk
attribute [local simp] MarshallHall.wordValue_nil



set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
open MarshallHall
universe u
variable {α : Type u} [DecidableEq α]
set_option backward.isDefEq.respectTransparency false
namespace MarshallHall
theorem _root_.solution
    (H : Subgroup (FreeGroup α))
    (A : Set (LeftCosetQuotient H)) (base : A)
    [MulAction (FreeGroup α) A]
    (word_action : ∀ (w : List (α × Bool)), coreCondition A w →
      ((FreeGroup.mk w : FreeGroup α) • base : A).1 =
        (Quotient.mk'' (wordValue w) : LeftCosetQuotient H))
    (w : List (α × Bool)) (hw : coreCondition A w) :
    let O : Set A := MulAction.orbit (FreeGroup α) base
    let baseO : O := ⟨base, MulAction.mem_orbit_self base⟩
    let V := ActionCategory (FreeGroup α) O
    letI : IsFreeGroupoid V := freeActionGroupoidIsFree α O
    let P := goodSymmetricSubquiver H (fun z : O => (z.1 : A).1)
    let r : P := ActionCategory.objEquiv (FreeGroup α) O baseO
    ∃ p : @Path (WideSubquiver.toType
        (Symmetrify (IsFreeGroupoid.Generators V)) P) P.quiver r
        (ActionCategory.objEquiv (FreeGroup α) O
          ((FreeGroup.mk w : FreeGroup α) • baseO)),
      (symPathHom (G := V)
        (a := (show Symmetrify (IsFreeGroupoid.Generators V) from
          (show V from r)))
        (forgetSubquiverPath p)).val = FreeGroup.mk w := by
  let O : Set A := MulAction.orbit (FreeGroup α) base
  let baseO : O := ⟨base, MulAction.mem_orbit_self base⟩
  let V := ActionCategory (FreeGroup α) O
  letI : IsFreeGroupoid V := freeActionGroupoidIsFree α O
  let P := goodSymmetricSubquiver H (fun z : O => (z.1 : A).1)
  let r : P := ActionCategory.objEquiv (FreeGroup α) O baseO
  have corePath : ∀ (w : List (α × Bool)), coreCondition A w →
      ∃ p : @Path (WideSubquiver.toType
        (Symmetrify (IsFreeGroupoid.Generators V)) P) P.quiver r
        (ActionCategory.objEquiv (FreeGroup α) O
          ((FreeGroup.mk w : FreeGroup α) • baseO)),
        (symPathHom (G := V)
          (a := (show Symmetrify (IsFreeGroupoid.Generators V) from
            (show V from r)))
          (forgetSubquiverPath p)).val = FreeGroup.mk w := by
    intro w
    induction w with
    | nil =>
        intro hw
        have hbase : (FreeGroup.mk [] : FreeGroup α) • baseO = baseO := by
          rw [← FreeGroup.one_eq_mk, one_smul]
        rw [hbase]
        refine ⟨Path.nil, ?_⟩
        rw [forgetSubquiverPath_nil]
        change (1 : FreeGroup α) = FreeGroup.mk []
        rw [FreeGroup.one_eq_mk]
    | cons x w ih =>
        rcases x with ⟨a, b⟩
        cases b with
        | false =>
            intro hw
            have htail : coreCondition A w := coreCondition_tail hw
            have hs := word_action w htail
            have ht := word_action ((a, false) :: w) hw
            let sourceO : O := (FreeGroup.mk w : FreeGroup α) • baseO
            let targetO : O :=
              (FreeGroup.mk ((a, false) :: w) : FreeGroup α) • baseO
            let e : (ActionCategory.objEquiv (FreeGroup α) O targetO ⟶
                ActionCategory.objEquiv (FreeGroup α) O sourceO) :=
              ⟨a, by
                change FreeGroup.of a • targetO = sourceO
                dsimp [sourceO, targetO]
                rw [show FreeGroup.mk ((a, false) :: w) =
                    (FreeGroup.of a)⁻¹ * FreeGroup.mk w by
                  calc
                    FreeGroup.mk ((a, false) :: w) =
                        wordValue ((a, false) :: w) :=
                      (wordValue_eq_freeGroup_mk _).symm
                    _ = signedLetter (a, false) * wordValue w := rfl
                    _ = (FreeGroup.of a)⁻¹ * FreeGroup.mk w := by
                      simp [signedLetter, wordValue_eq_freeGroup_mk]]
                simp [smul_smul]⟩
            have hsO : (sourceO.1 : A).1 =
                (Quotient.mk'' (wordValue w) : LeftCosetQuotient H) := by
              change ((FreeGroup.mk w : FreeGroup α) • base : A).1 = _
              exact hs
            have htO : (targetO.1 : A).1 =
                (Quotient.mk'' (wordValue ((a, false) :: w)) :
                  LeftCosetQuotient H) := by
              change ((FreeGroup.mk ((a, false) :: w) : FreeGroup α) • base : A).1 = _
              exact ht
            have heP :
                (Sum.inr e :
                  (ActionCategory.objEquiv (FreeGroup α) O sourceO ⟶
                    ActionCategory.objEquiv (FreeGroup α) O targetO) ⊕
                  (ActionCategory.objEquiv (FreeGroup α) O targetO ⟶
                    ActionCategory.objEquiv (FreeGroup α) O sourceO)) ∈
                P (ActionCategory.objEquiv (FreeGroup α) O sourceO)
                  (ActionCategory.objEquiv (FreeGroup α) O targetO) := by
              change goodGeneratorEdge H (fun z : O => (z.1 : A).1) e
              change leftMulEquiv H (FreeGroup.of a) (targetO.1 : A).1 =
                (sourceO.1 : A).1
              rw [htO, hsO, leftMulEquiv_mk]
              simp [wordValue, signedLetter]
            obtain ⟨hp, hhp⟩ := ih htail
            refine ⟨Path.cons hp ⟨Sum.inr e, heP⟩, ?_⟩
            rw [forgetSubquiverPath_cons]
            rw [symPathHom.eq_def, ActionCategory.comp_val]
            simp only [Sum.recOn]
            rw [hhp]
            rw [← CategoryTheory.Groupoid.inv_eq_inv]
            change (FreeGroup.of a)⁻¹ * FreeGroup.mk w =
              FreeGroup.mk ((a, false) :: w)
            have hmk : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := by
              rw [← wordValue_eq_freeGroup_mk]
              simp [wordValue, signedLetter]
            calc
              (FreeGroup.of a)⁻¹ * FreeGroup.mk w =
                  FreeGroup.mk [(a, false)] * FreeGroup.mk w := by rw [hmk]
              _ = FreeGroup.mk ([(a, false)] ++ w) :=
                FreeGroup.mul_mk.symm
              _ = FreeGroup.mk ((a, false) :: w) := rfl
        | true =>
            intro hw
            have htail : coreCondition A w := coreCondition_tail hw
            have hs := word_action w htail
            have ht := word_action ((a, true) :: w) hw
            let sourceO : O := (FreeGroup.mk w : FreeGroup α) • baseO
            let targetO : O :=
              (FreeGroup.mk ((a, true) :: w) : FreeGroup α) • baseO
            let e : (ActionCategory.objEquiv (FreeGroup α) O sourceO ⟶
                ActionCategory.objEquiv (FreeGroup α) O targetO) :=
              ⟨a, by
                change FreeGroup.of a • sourceO = targetO
                dsimp [sourceO, targetO]
                rw [show FreeGroup.mk ((a, true) :: w) =
                    FreeGroup.of a * FreeGroup.mk w by
                  calc
                    FreeGroup.mk ((a, true) :: w) =
                        wordValue ((a, true) :: w) :=
                      (wordValue_eq_freeGroup_mk _).symm
                    _ = signedLetter (a, true) * wordValue w := rfl
                    _ = FreeGroup.of a * FreeGroup.mk w := by
                      simp [signedLetter, wordValue_eq_freeGroup_mk]]
                simp [smul_smul]⟩
            have hsO : (sourceO.1 : A).1 =
                (Quotient.mk'' (wordValue w) : LeftCosetQuotient H) := by
              change ((FreeGroup.mk w : FreeGroup α) • base : A).1 = _
              exact hs
            have htO : (targetO.1 : A).1 =
                (Quotient.mk'' (wordValue ((a, true) :: w)) :
                  LeftCosetQuotient H) := by
              change ((FreeGroup.mk ((a, true) :: w) : FreeGroup α) • base : A).1 = _
              exact ht
            have heP :
                (Sum.inl e :
                  (ActionCategory.objEquiv (FreeGroup α) O sourceO ⟶
                    ActionCategory.objEquiv (FreeGroup α) O targetO) ⊕
                  (ActionCategory.objEquiv (FreeGroup α) O targetO ⟶
                    ActionCategory.objEquiv (FreeGroup α) O sourceO)) ∈
                P (ActionCategory.objEquiv (FreeGroup α) O sourceO)
                  (ActionCategory.objEquiv (FreeGroup α) O targetO) := by
              change goodGeneratorEdge H (fun z : O => (z.1 : A).1) e
              change leftMulEquiv H (FreeGroup.of a) (sourceO.1 : A).1 =
                (targetO.1 : A).1
              rw [hsO, htO, leftMulEquiv_mk]
              simp [wordValue, signedLetter]
            obtain ⟨hp, hhp⟩ := ih htail
            refine ⟨Path.cons hp ⟨Sum.inl e, heP⟩, ?_⟩
            rw [forgetSubquiverPath_cons]
            rw [symPathHom.eq_def, ActionCategory.comp_val]
            simp only [Sum.recOn]
            rw [hhp]
            change FreeGroup.of a * FreeGroup.mk w =
              FreeGroup.mk ((a, true) :: w)
            have hmk : FreeGroup.mk [(a, true)] = FreeGroup.of a := by
              rw [← wordValue_eq_freeGroup_mk]
              simp [wordValue, signedLetter]
            calc
              FreeGroup.of a * FreeGroup.mk w =
                  FreeGroup.mk [(a, true)] * FreeGroup.mk w := by rw [hmk]
              _ = FreeGroup.mk ([(a, true)] ++ w) :=
                FreeGroup.mul_mk.symm
              _ = FreeGroup.mk ((a, true) :: w) := rfl
  exact corePath w hw
end MarshallHall
