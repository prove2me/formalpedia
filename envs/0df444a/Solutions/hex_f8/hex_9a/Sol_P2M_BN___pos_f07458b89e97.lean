-- Prove2me | solution 1 for P2M_BN___pos_f07458b89e97
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:22:13.446133+00:00
-- url     : https://prove2.me/submissions/0b40f359-d5de-42c4-bf43-8b50035a7c03

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic


set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
theorem _root_.solution (hq : ∀ i, 0 < q i) : 0 < Δ t q  := by
  have hpd : (𝒜 t q).PosDef := by
    unfold 𝒜
    refine Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_sum _ fun i _ => ?_)
    have := Matrix.posSemidef_vecMulVec_self_star (v (t i))
    rw [star_trivial] at this
    exact this.smul (hq i).le
  exact hpd.det_pos



