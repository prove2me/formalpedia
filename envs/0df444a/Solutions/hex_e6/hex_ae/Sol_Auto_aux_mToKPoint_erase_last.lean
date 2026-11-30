-- Prove2me | solution 1 for Auto.aux_mToKPoint_erase_last
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:56:28.78914+00:00
-- url     : https://prove2.me/submissions/f4d1f3e2-6ccf-4c2b-ba3e-d54d5f6956be

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_e1.hex_f1.Thm_Auto_aux_coordinateSum_lastCases


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ)
    (z : RealVector (d + 2) × ℝ) (q : ℝ) (r : RealVector d) :
    (eraseVector (Fin.last (d + 1))
        (mToKPoint (d + 2) (by omega) z
          ((aux_lastFibreEquiv d z.2).symm (q, r))).1,
      eraseVector (Fin.last (d + 1))
        (mToKPoint (d + 2) (by omega) z
          ((aux_lastFibreEquiv d z.2).symm (q, r))).2) =
      mToKPoint (d + 1) (by omega)
        (eraseVector (Fin.last (d + 1)) z.1, z.2 - q) r := by
  have hp : ((aux_lastFibreEquiv d z.2).symm (q, r) : RealVector ((d + 2) - 1)) =
      (Fin.lastCases (z.2 - coordinateSum r - q) (fun j => r j) :
        RealVector ((d + 2) - 1)) := rfl
  have hlastBig : lastIndex (d + 2) (by omega) = Fin.last (d + 1) := Fin.ext rfl
  have hlastSmall : lastIndex (d + 1) (by omega) = Fin.last d := Fin.ext rfl
  rw [hp]
  apply Prod.ext
  · funext a
    refine Fin.lastCases ?_ (fun b => ?_) a
    · have hbig_nonlast : (Fin.last d).castSucc ≠ Fin.last (d + 1) := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at hv
        omega
      simp only [eraseVector, mToKPoint, hlastBig, Nat.add_one_sub_one,
        aux_coordinateSum_lastCases, Fin.succAbove_last, hbig_nonlast, ↓reduceDIte,
        Fin.val_castSucc, Fin.val_last, hlastSmall]
      have hidx : (⟨d, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext rfl
      rw [hidx]
      simp
      ring
    · have hbig_nonlast : b.castSucc.castSucc ≠ Fin.last (d + 1) := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at hv
        omega
      have hsmall_nonlast : b.castSucc ≠ Fin.last d := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at hv
        omega
      simp only [eraseVector, mToKPoint, hlastBig, Nat.add_one_sub_one,
        aux_coordinateSum_lastCases, Fin.succAbove_last, hbig_nonlast, ↓reduceDIte,
        Fin.val_castSucc, hlastSmall, hsmall_nonlast, Fin.eta, add_right_inj]
      have hidx : (⟨b.1, by omega⟩ : Fin (d + 1)) = b.castSucc := Fin.ext rfl
      rw [hidx]
      simp
  · funext a
    refine Fin.lastCases ?_ (fun b => ?_) a
    · simp only [eraseVector, mToKPoint, hlastBig, Nat.add_one_sub_one,
        aux_coordinateSum_lastCases, Fin.succAbove_last, Fin.castSucc_ne_last, ↓reduceDIte,
        Fin.val_castSucc, Fin.val_last, hlastSmall]
      have hidx : (⟨d, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext rfl
      rw [hidx]
      simp
      ring
    · have hbig_nonlast : b.castSucc.castSucc ≠ Fin.last (d + 1) := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at hv
        omega
      have hsmall_nonlast : b.castSucc ≠ Fin.last d := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at hv
        omega
      simp only [eraseVector, mToKPoint, hlastBig, Nat.add_one_sub_one,
        aux_coordinateSum_lastCases, Fin.succAbove_last, hbig_nonlast, ↓reduceDIte,
        Fin.val_castSucc, hlastSmall, hsmall_nonlast, Fin.eta]
      have hidx : (⟨b.1, by omega⟩ : Fin (d + 1)) = b.castSucc := Fin.ext rfl
      rw [hidx]
      simp
end Auto
