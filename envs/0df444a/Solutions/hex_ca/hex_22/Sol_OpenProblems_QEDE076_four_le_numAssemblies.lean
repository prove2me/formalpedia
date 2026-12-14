-- Prove2me | solution 1 for OpenProblems.QEDE076.four_le_numAssemblies
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T18:34:26.611579+00:00
-- url     : https://prove2.me/submissions/d7cc833c-0d5d-4c98-92eb-e26f3cfd57e6

import Mathlib
import Definitions.hex_10.hex_f2.Def_QED_E076

open OpenProblems.QEDE076

namespace QEDE076Rot

variable {n k : ℕ}

/-- `Fits` is symmetric: a tab meets a blank of the same type. -/
theorem fits_symm {x y : Label k} (h : Fits x y) : Fits y x := by
  obtain ⟨t, b, hx, hy⟩ := h
  exact ⟨t, !b, hy, by simpa using hx⟩

/-- Clockwise quarter turn of the grid: the cell in row `i`, column `j`
goes to row `j`, column `n-1-i`. -/
def rotc (n : ℕ) : Cell n ≃ Cell n where
  toFun c := (c.2, c.1.rev)
  invFun c := (c.2.rev, c.1)
  left_inv := by rintro ⟨i, j⟩; simp
  right_inv := by rintro ⟨i, j⟩; simp

@[simp] theorem rotc_symm_apply (c : Cell n) : (rotc n).symm c = (c.2.rev, c.1) := rfl

/-- One clockwise quarter turn of a labelling of the grid. -/
def rot1 (L : Cell n → Fin 4 → Label k) : Cell n → Fin 4 → Label k :=
  fun c d => L ((rotc n).symm c) (d - 1)

/-- A quarter turn carries border sides to border sides. -/
theorem onBorder_rot (c : Cell n) (d : Fin 4) :
    OnBorder ((rotc n).symm c) (d - 1) ↔ OnBorder c d := by
  obtain ⟨a, b⟩ := c
  have hb := b.isLt
  have ha := a.isLt
  fin_cases d <;>
    simp [OnBorder, rotc, Fin.val_rev, show (-1 : Fin 4) = 3 from rfl] <;> omega

/-- Rotating a valid labelling gives a valid labelling. -/
theorem valid_rot1 {L : Cell n → Fin 4 → Label k} (h : Valid L) : Valid (rot1 L) := by
  obtain ⟨hb, hh, hv⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro c d
    show L ((rotc n).symm c) (d - 1) = none ↔ OnBorder c d
    rw [hb]
    exact onBorder_rot c d
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h1 h2
    simp only at h1 h2
    subst h1
    show Fits (L ((rotc n).symm (a, b)) (1 - 1)) (L ((rotc n).symm (a, b')) (3 - 1))
    have e1 : (1 - 1 : Fin 4) = 0 := rfl
    have e2 : (3 - 1 : Fin 4) = 2 := rfl
    rw [e1, e2, rotc_symm_apply, rotc_symm_apply]
    refine fits_symm (hv (b'.rev, a) (b.rev, a) rfl ?_)
    have hb' := b'.isLt
    simp only [Fin.val_rev]
    omega
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h1 h2
    simp only at h1 h2
    subst h1
    show Fits (L ((rotc n).symm (a, b)) (2 - 1)) (L ((rotc n).symm (a', b)) (0 - 1))
    have e1 : (2 - 1 : Fin 4) = 1 := rfl
    have e2 : (0 - 1 : Fin 4) = 3 := rfl
    rw [e1, e2, rotc_symm_apply, rotc_symm_apply]
    exact hh (b.rev, a) (b.rev, a') rfl h2

/-- Every iterate of a quarter turn preserves validity. -/
theorem valid_iter_rot1 {L : Cell n → Fin 4 → Label k} (h : Valid L) (m : ℕ) :
    Valid (rot1^[m] L) := by
  induction m with
  | zero => simpa using h
  | succ m ih => rw [Function.iterate_succ_apply']; exact valid_rot1 ih

/-- The assembly that rotates the whole square clockwise by `q` quarter turns. -/
def rotAsm (n : ℕ) (q : Fin 4) : Equiv.Perm (Cell n) × (Cell n → Fin 4) :=
  ((rotc n) ^ (q : ℕ), fun _ => q)

theorem symm_pow_succ (m : ℕ) (c : Cell n) :
    ((rotc n) ^ (m + 1)).symm c = ((rotc n) ^ m).symm ((rotc n).symm c) := by
  rw [pow_succ']; rfl

theorem iter_rot1 (L : Cell n → Fin 4 → Label k) (m : ℕ) (c : Cell n) (d : Fin 4) :
    rot1^[m] L c d = L (((rotc n) ^ m).symm c) ((fun e : Fin 4 => e - 1)^[m] d) := by
  induction m generalizing c d with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    show (rot1^[m] L) ((rotc n).symm c) (d - 1) = _
    rw [ih, symm_pow_succ, Function.iterate_succ_apply]

theorem sub_one_iterate (q d : Fin 4) : (fun e : Fin 4 => e - 1)^[(q : ℕ)] d = d - q := by
  revert q d; decide

theorem placed_rotAsm (side : Cell n → Fin 4 → Label k) (q : Fin 4) :
    placed side (rotAsm n q) = rot1^[(q : ℕ)] side := by
  funext c d
  rw [iter_rot1, sub_one_iterate]
  rfl

/-- The whole-square rotations of a valid jigsaw are valid assemblies. -/
theorem valid_placed_rotAsm {side : Cell n → Fin 4 → Label k} (h : Valid side) (q : Fin 4) :
    Valid (placed side (rotAsm n q)) := by
  rw [placed_rotAsm]
  exact valid_iter_rot1 h _

/-- **Every valid n×n jigsaw has at least four assemblies**: the four rotations of the solved
one. -/
theorem four_le_numAssemblies (hn : 1 ≤ n) {side : Cell n → Fin 4 → Label k}
    (h : Valid side) : 4 ≤ numAssemblies side := by
  let c0 : Cell n := (⟨0, hn⟩, ⟨0, hn⟩)
  have hinj : Function.Injective
      (fun q : Fin 4 => (⟨rotAsm n q, valid_placed_rotAsm h q⟩ :
        {a : Equiv.Perm (Cell n) × (Cell n → Fin 4) // Valid (placed side a)})) := by
    intro q q' hqq
    have h2 := congrArg
      (fun x : {a : Equiv.Perm (Cell n) × (Cell n → Fin 4) // Valid (placed side a)} =>
        (x.1).2 c0) hqq
    simpa [rotAsm] using h2
  have hc := Nat.card_le_card_of_injective _ hinj
  simpa [numAssemblies] using hc

end QEDE076Rot

open OpenProblems.QEDE076 in
theorem solution {n k : ℕ} (hn : 1 ≤ n) (side : Cell n → Fin 4 → Label k)
    (h : Valid side) : 4 ≤ numAssemblies side :=
  QEDE076Rot.four_le_numAssemblies hn h

