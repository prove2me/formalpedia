-- Prove2me | solution 1 for BN.det_elimKernelZZ_compl_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:41:57.872979+00:00
-- url     : https://prove2.me/submissions/8656f5a2-3b26-4021-bc7a-6c4d7e77ba6f

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Theorems.hex_e7.hex_4e.Thm_BN_det_elimKernelZZ_submatrix_nonneg
import Theorems.hex_cb.hex_ae.Thm_BN_elimSnoc_strictMono
import Theorems.hex_1b.hex_2c.Thm_BN_det_submatrix_subtype_eq_orderEmb
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix


set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
namespace BN
theorem _root_.solution (t : Fin k → ℝ)
    (ht : ∀ i, 0 < t i) (hmono : Monotone t)
    {m : ℕ} {e : Fin m → Fin k} (he : StrictMono e)
    {αidx jidx : Fin k} (hα : ∀ i, e i < αidx) (hj : ∀ i, e i < jidx)
    (S : Finset (Fin m.succ)) :
    0 ≤ ((elimKernelZZ t).submatrix
      (elimSnoc e αidx ∘ (Subtype.val : {x // x ∈ Sᶜ} → Fin m.succ))
      (elimSnoc e jidx ∘ (Subtype.val : {x // x ∈ Sᶜ} → Fin m.succ))).det := by
  have hre :=
    det_submatrix_subtype_eq_orderEmb
      ((elimKernelZZ t).submatrix (elimSnoc e αidx) (elimSnoc e jidx)) Sᶜ
  have hsm :
      ((elimKernelZZ t).submatrix (elimSnoc e αidx) (elimSnoc e jidx)).submatrix
          (Subtype.val : {x // x ∈ Sᶜ} → Fin m.succ) Subtype.val =
        (elimKernelZZ t).submatrix
          (elimSnoc e αidx ∘ (Subtype.val : {x // x ∈ Sᶜ} → Fin m.succ))
          (elimSnoc e jidx ∘ (Subtype.val : {x // x ∈ Sᶜ} → Fin m.succ)) := by
    ext i j
    rfl
  rw [← hsm, hre]
  refine det_elimKernelZZ_submatrix_nonneg t ht hmono ?_ ?_
  · exact (elimSnoc_strictMono he hα).comp (Sᶜ.orderEmbOfFin rfl).strictMono
  · exact (elimSnoc_strictMono he hj).comp (Sᶜ.orderEmbOfFin rfl).strictMono
end BN
