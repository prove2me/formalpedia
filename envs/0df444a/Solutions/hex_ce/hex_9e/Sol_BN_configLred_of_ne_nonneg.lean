-- Prove2me | solution 1 for BN.configLred_of_ne_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:32:08.540654+00:00
-- url     : https://prove2.me/submissions/45ca15e1-cf36-486a-bf02-d24200c78272

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_21.hex_20.Thm_BN_configQ_pos
import Theorems.hex_6a.hex_af.Thm_BN_configLred_of_ne

set_option autoImplicit true
open Matrix
open scoped Matrix
open BN
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type*} [CommRing R]
set_option linter.unusedSectionVars false
noncomputable section
open Finset
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
namespace BN
theorem _root_.solution (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j)
    (hγ : 0 < configγ s t ρ x) {j ℓ : Fin p} (hjl : j ≠ ℓ) :
    0 ≤ -(configLred s t ρ x hs hρ hγ j ℓ) := by
  rw [configLred_of_ne s t ρ x hs hρ hγ hjl]
  refine mul_nonneg (mul_nonneg (hρ j).le (hρ ℓ).le) (add_nonneg ?_ ?_)
  · exact sum_nonneg fun i _ =>
      mul_nonneg
        (mul_nonneg (configQ_pos s t hρ x (hs i)).le (sq_nonneg _))
        (sq_nonneg _)
  · exact div_nonneg
      (mul_nonneg
        (sum_nonneg fun i _ =>
          mul_nonneg (configQ_pos s t hρ x (hs i)).le (sq_nonneg _))
        (sum_nonneg fun i _ =>
          mul_nonneg (configQ_pos s t hρ x (hs i)).le (sq_nonneg _)))
      hγ.le
end BN
