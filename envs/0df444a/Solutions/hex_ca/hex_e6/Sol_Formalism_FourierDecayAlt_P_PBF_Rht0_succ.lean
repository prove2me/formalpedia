-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.Rht0_succ
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T06:52:42.669162+00:00
-- url     : https://prove2.me/submissions/54c8115a-2629-412d-b864-ce2bc5b7770f

import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Mathlib.Tactic
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
set_option maxHeartbeats 1000000

section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Matrix
open scoped ComplexConjugate

namespace Aux
section
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}

abbrev Mn (A : Type) (n : ℕ) := SlopeTestRemainingChoices (Fin n) A

theorem l_add (M N : Mn A n) : PBF.liftM (M + N) = (PBF.liftM M + PBF.liftM N : Mn A (n+1)) := by
  ext z z'
  unfold PBF.liftM
  simp only [Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem l_zero : PBF.liftM (0 : Mn A n) = (0 : Mn A (n+1)) := by
  ext z z'
  unfold PBF.liftM
  simp

theorem l_one : PBF.liftM (1 : Mn A n) = (1 : Mn A (n+1)) := by
  ext z z'
  unfold PBF.liftM
  simp only [Matrix.of_apply, Matrix.one_apply]
  by_cases h : z = z'
  · subst h; simp
  · rw [if_neg h]
    split_ifs with h0 h1
    · exact absurd (by rw [← Fin.cons_self_tail z, ← Fin.cons_self_tail z', h0, h1]) h
    · rfl
    · rfl

theorem l_mul (M N : Mn A n) : PBF.liftM (M * N) = (PBF.liftM M * PBF.liftM N : Mn A (n+1)) := by
  ext z z'
  rw [Matrix.mul_apply, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (z 0)]
  · unfold PBF.liftM
    simp only [Matrix.of_apply, Fin.consEquiv_apply, Fin.cons_zero, Fin.tail_cons, if_true]
    split_ifs with h
    · rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      show _ = M (Fin.tail z) (Fin.tail (Fin.cons (α := fun _ : Fin (n+1) => Fin 2) (z 0) x))
        * N (Fin.tail (Fin.cons (α := fun _ : Fin (n+1) => Fin 2) (z 0) x)) (Fin.tail z')
      rw [Fin.tail_cons]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero (fun w _ => ?_)
    unfold PBF.liftM
    simp only [Matrix.of_apply, Fin.consEquiv_apply, Fin.cons_zero]
    rw [if_neg (Ne.symm hb), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem l_smul (c : ℂ) (M : Mn A n) : PBF.liftM (c • M) = (c • PBF.liftM M : Mn A (n+1)) := by
  ext z z'
  unfold PBF.liftM
  simp only [Matrix.of_apply, Matrix.smul_apply]
  split_ifs <;> simp

theorem l_neg (M : Mn A n) : PBF.liftM (-M) = (-PBF.liftM M : Mn A (n+1)) := by
  ext z z'
  unfold PBF.liftM
  simp only [Matrix.of_apply, Matrix.neg_apply]
  split_ifs <;> simp

theorem l_sub (M N : Mn A n) : PBF.liftM (M - N) = (PBF.liftM M - PBF.liftM N : Mn A (n+1)) := by
  rw [sub_eq_add_neg, l_add, l_neg, ← sub_eq_add_neg]

def hom : Mn A n →+* Mn A (n+1) where
  toFun := PBF.liftM
  map_one' := l_one
  map_mul' := l_mul
  map_zero' := l_zero
  map_add' := l_add

theorem l_sum {ι : Type} (s : Finset ι) (f : ι → Mn A n) : PBF.liftM (∑ i ∈ s, f i) = (∑ i ∈ s, PBF.liftM (f i) : Mn A (n+1)) :=
  map_sum (hom (A := A) (n := n)) f s

theorem l_eU (a : Fin n) (i j : Fin 2) : (eU a.succ i j : Mn A (n+1)) = PBF.liftM (eU a i j) := by
  ext z z'
  unfold PBF.liftM Wd.eU
  simp only [Matrix.of_apply]
  have key : (z a.succ = i ∧ z' a.succ = j ∧ ∀ b, b ≠ a.succ → z b = z' b) ↔
      (z 0 = z' 0 ∧ (Fin.tail z a = i ∧ Fin.tail z' a = j ∧ ∀ b, b ≠ a → Fin.tail z b = Fin.tail z' b)) := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h3 0 (Fin.succ_ne_zero a).symm, h1, h2, fun b hb => h3 b.succ (fun e => hb (Fin.succ_injective _ e))⟩
    · rintro ⟨h0, h1, h2, h3⟩
      refine ⟨h1, h2, fun b => ?_⟩
      refine Fin.cases ?_ (fun b' => ?_) b
      · exact fun _ => h0
      · exact fun hb => h3 b' (fun e => hb (by rw [e]))
  simp only [key, ite_and]
  split_ifs <;> rfl

theorem l_trans (M : Mn A n) : (PBF.liftM M : Mn A (n+1))ᵀ = PBF.liftM Mᵀ := by
  ext z z'
  unfold PBF.liftM
  simp only [Matrix.transpose_apply, Matrix.of_apply, eq_comm]

theorem l_io (x : A) : PBF.liftM (Wd.io x : Mn A n) = (Wd.io x : Mn A (n+1)) := by
  ext z z'
  have e : ∀ m, (Wd.io x : Mn A m) = Matrix.diagonal (fun _ => x) := fun _ => rfl
  rw [e, e]
  unfold PBF.liftM
  simp only [Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h : z = z'
  · subst h; simp
  · rw [if_neg h]
    split_ifs with h0 h1
    · exact absurd (by rw [← Fin.cons_self_tail z, ← Fin.cons_self_tail z', h0, h1]) h
    · rfl
    · rfl

theorem p0 (a : Fin n) : (P0 a.succ : M2 (Mn A (n+1))) = (P0 a).map PBF.liftM := by
  ext i j : 2
  unfold Wd.P0
  rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, l_eU]

theorem q0 (a : Fin n) : (Q0 a.succ : M2 (Mn A (n+1))) = (Q0 a).map PBF.liftM := by
  ext i j : 2
  unfold Wd.Q0
  rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, l_eU]

theorem refl' (D : ℂ) (X : M2 (Mn A n)) : (D - 1)⁻¹ • (D • (1 : M2 (Mn A (n+1))) - X.map PBF.liftM)
    = ((D - 1)⁻¹ • (D • (1 : M2 (Mn A n)) - X)).map PBF.liftM := by
  ext i j : 2
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, l_smul, l_sub]
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp only [l_one, l_zero]

theorem rh (a : Fin n) (D : ℂ) : (Rh0 a.succ D : M2 (Mn A (n+1))) = (Rh0 a D).map PBF.liftM := by
  unfold Wd.Rh0
  rw [p0, refl']

theorem rht (a : Fin n) (D : ℂ) : (Rht0 a.succ D : M2 (Mn A (n+1))) = (Rht0 a D).map PBF.liftM := by
  unfold Wd.Rht0
  rw [q0, refl']

theorem m_mul (X Y : M2 (Mn A n)) : (X * Y).map PBF.liftM = (X.map PBF.liftM * Y.map PBF.liftM : M2 (Mn A (n+1))) :=
  Matrix.map_mul (f := (hom (A := A) (n := n)))

theorem ins_succ (a : Fin n) (M : M2 (Mn A n)) : (ins a.succ (M.map PBF.liftM) : Mn A (n+1)) = PBF.liftM (ins a M) := by
  unfold Wd.ins
  rw [l_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [l_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [l_mul, ← l_eU, Matrix.map_apply]

theorem ttw (QQ : ℂ → M2 A) (u : List (Letter ℂ (Fin n))) (Y : ℂ) :
    (TTw QQ (u.map upL) Y : M2 (Mn A (n+1))) = (TTw QQ u Y).map PBF.liftM := by
  induction u generalizing Y with
  | nil =>
    show lift0 (QQ Y) = (lift0 (QQ Y) : M2 (Mn A n)).map PBF.liftM
    ext i j : 2
    unfold Wd.lift0
    simp only [Matrix.map_apply, l_io]
  | cons l u ih =>
    show (if l.plus then TTw QQ (u.map upL) Y * Rh0 l.intersection_update_fsHerm_neg_one.succ (Y - l.pt)
        else Rht0 l.intersection_update_fsHerm_neg_one.succ (l.pt - Y) * TTw QQ (u.map upL) Y)
      = (if l.plus then TTw QQ u Y * Rh0 l.intersection_update_fsHerm_neg_one (Y - l.pt)
        else Rht0 l.intersection_update_fsHerm_neg_one (l.pt - Y) * TTw QQ u Y : M2 (Mn A n)).map PBF.liftM
    rw [ih]
    split_ifs
    · rw [rh, m_mul]
    · rw [rht, m_mul]

theorem rrw (QQ : ℂ → M2 A) (u : List (Letter ℂ (Fin n))) : (RRw QQ (u.map upL) : Mn A (n+1)) = PBF.liftM (RRw QQ u) := by
  induction u with
  | nil => exact l_one.symm
  | cons l u ih =>
    show RRw QQ (u.map upL) * ins l.intersection_update_fsHerm_neg_one.succ
        (if l.plus then TTw QQ (u.map upL) l.pt else (TTw QQ (u.map upL) l.pt)ᵀ)
      = PBF.liftM (RRw QQ u * ins l.intersection_update_fsHerm_neg_one (if l.plus then TTw QQ u l.pt else (TTw QQ u l.pt)ᵀ))
    rw [l_mul, ih, ← ins_succ, ttw]
    congr 2
    split_ifs
    · rfl
    · rw [Matrix.transpose_map]

theorem jm : (YangianSpanCharacter.T.J (Mn A (n+1))) = (YangianSpanCharacter.T.J (Mn A n)).map PBF.liftM := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [YangianSpanCharacter.T.J, Matrix.map_apply, l_zero, l_one, l_neg]

theorem jl (L : List (Letter ℂ (Fin n))) : JL (L.map upL) = (PBF.liftM (JL L) : Mn A (n+1)) := by
  induction L with
  | nil => exact l_one.symm
  | cons l L ih =>
    show ins l.intersection_update_fsHerm_neg_one.succ
        (if l.plus then YangianSpanCharacter.T.J (Mn A (n+1)) else (YangianSpanCharacter.T.J (Mn A (n+1)))ᵀ) * JL (L.map upL)
      = PBF.liftM (ins l.intersection_update_fsHerm_neg_one
        (if l.plus then YangianSpanCharacter.T.J (Mn A n) else (YangianSpanCharacter.T.J (Mn A n))ᵀ) * JL L)
    rw [l_mul, ih, ← ins_succ, jm]
    congr 2
    split_ifs
    · rfl
    · rw [Matrix.transpose_map]
end
end Aux
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}
theorem _root_.solution (a : Fin n) (D : ℂ) : (Rht0 a.succ D : M2 (SlopeTestRemainingChoices (Fin (n + 1)) A)) = (Rht0 a D).map Formalism.FourierDecayAlt.P.PBF.liftM  := by
  exact Aux.rht a D

