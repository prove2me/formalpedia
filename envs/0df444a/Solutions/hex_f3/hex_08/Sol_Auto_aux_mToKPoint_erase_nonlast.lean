-- Prove2me | solution 1 for Auto.aux_mToKPoint_erase_nonlast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:55:57.87061+00:00
-- url     : https://prove2.me/submissions/1b89126f-f9f9-4d65-816c-88d9d40997fe

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_7a.hex_fe.Thm_Auto_aux_coordinateSum_insertNth
public import Theorems.hex_43.hex_1d.Thm_Auto_aux_succAbove_last
public import Theorems.hex_92.hex_a9.Thm_Auto_aux_succAbove_nonlast_comm

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ)
    (i : Fin (d + 2)) (hi : i ≠ Fin.last (d + 1))
    (z : RealVector (d + 2) × ℝ) (r : RealVector d) (q : ℝ) :
    (eraseVector i (mToKPoint (d + 2) (by omega) z
      ((aux_nonlastIndex (d + 1) i hi).insertNth q r)).1,
      eraseVector i (mToKPoint (d + 2) (by omega) z
        ((aux_nonlastIndex (d + 1) i hi).insertNth q r)).2) =
      mToKPoint (d + 1) (by omega) (eraseVector i z.1, z.2 - q) r := by
  let j : Fin (d + 1) := aux_nonlastIndex (d + 1) i hi
  have hsum : coordinateSum (j.insertNth q r) = q + coordinateSum r :=
    aux_coordinateSum_insertNth d j r q
  apply Prod.ext <;> funext a
  · by_cases ha : a = Fin.last d
    · subst a
      have hlast := aux_succAbove_last d i hi
      have htop : (⟨d + 1, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) := Fin.ext rfl
      have hbottom : (⟨d, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext rfl
      simp [eraseVector, mToKPoint, lastIndex, j, hlast, hsum, htop, hbottom]
      ring
    · let b : Fin d := aux_nonlastIndex d a ha
      have hcomm := aux_succAbove_nonlast_comm d i hi a ha
      have htop : (⟨d + 1, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) := Fin.ext rfl
      have hbottom : (⟨d, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext rfl
      have hglobal : i.succAbove a ≠ Fin.last (d + 1) := by
        rw [hcomm]
        exact Fin.ne_last_of_lt (j.succAbove b).castSucc_lt_last
      have hglobal_lt : (i.succAbove a).1 < d + 1 := by
        rw [hcomm]
        exact (j.succAbove b).isLt
      have hcast : (⟨(i.succAbove a).1, hglobal_lt⟩ : Fin (d + 1)) = j.succAbove b := by
        apply Fin.eq_of_val_eq
        change (i.succAbove a).1 = (j.succAbove b).1
        simpa [j, b] using congrArg (fun x : Fin (d + 2) => x.1) hcomm
      simp [eraseVector, mToKPoint, lastIndex, j, b, aux_nonlastIndex, ha, htop,
        hbottom, hglobal, hcast]
  · by_cases ha : a = Fin.last d
    · subst a
      have hlast := aux_succAbove_last d i hi
      have htop : (⟨d + 1, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) := Fin.ext rfl
      have hbottom : (⟨d, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext rfl
      simp [eraseVector, mToKPoint, lastIndex, j, hlast, hsum, htop, hbottom]
      ring
    · let b : Fin d := aux_nonlastIndex d a ha
      have hcomm := aux_succAbove_nonlast_comm d i hi a ha
      have htop : (⟨d + 1, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) := Fin.ext rfl
      have hbottom : (⟨d, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext rfl
      have hglobal : i.succAbove a ≠ Fin.last (d + 1) := by
        rw [hcomm]
        exact Fin.ne_last_of_lt (j.succAbove b).castSucc_lt_last
      have hglobal_lt : (i.succAbove a).1 < d + 1 := by
        rw [hcomm]
        exact (j.succAbove b).isLt
      have hcast : (⟨(i.succAbove a).1, hglobal_lt⟩ : Fin (d + 1)) = j.succAbove b := by
        apply Fin.eq_of_val_eq
        change (i.succAbove a).1 = (j.succAbove b).1
        simpa [j, b] using congrArg (fun x : Fin (d + 2) => x.1) hcomm
      simp [eraseVector, mToKPoint, lastIndex, j, b, aux_nonlastIndex, ha, htop,
        hbottom, hglobal, hcast]
end Auto
