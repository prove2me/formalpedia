-- Prove2me | solution 1 for SoberonConvexBody.ShellBounds.changed_character_mem_shellStrips
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:54:21.472267+00:00
-- url     : https://prove2.me/submissions/334e0255-bf1b-49fe-a716-5b9df258166b

import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Theorems.hex_61.hex_d5.Thm_SoberonConvexBody_ShellBounds_abs_of_closedSign_ne
import Theorems.hex_81.hex_8d.Thm_SoberonConvexBody_ShellBounds_signCharacter_ne_exists_index
import Theorems.hex_24.hex_17.Thm_SoberonConvexBody_ShellBounds_radial_symmDiff_band
import Theorems.hex_36.hex_bc.Thm_SoberonConvexBody_ShellBounds_radial_symmDiff_norm_bounds


set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry
namespace SoberonConvexBody.ShellBounds
theorem _root_.solution (tau eps B M : Real) (hB : 0 < B)
    (hM : 0 < M) (hsmall : |eps| * B ≤ 1/2)
    (hbound : forall u : E4, norm u = 1 -> |angularPerturbation tau u| ≤ B)
    (c : HyperplaneCfg) (q : Fin 4 -> E4)
    (hoff : forall i, |c.offset i| ≤ M*|eps|)
    (hnormal : forall i, norm (c.normal i - q i) ≤ M*|eps|)
    (I : Walsh4.Index) (x : E4)
    (hx : x ∈ symmDiff (radialSet tau eps) (Metric.closedBall (0 : E4) 1))
    (hne : Cells.signCharacter c I x ≠ Cells.signCharacter ⟨q, fun _ => 0⟩ I x) :
    x ∈ shellStrips (1-|eps| * B) (1+|eps| * B) q (6*M*|eps|) := by
  have hband := radial_symmDiff_band tau eps B hB hbound hx
  have hnorm := radial_symmDiff_norm_bounds tau eps B hB hsmall hbound hx
  obtain ⟨i, hi⟩ := signCharacter_ne_exists_index c q I x hne
  have hmargin := abs_of_closedSign_ne _ _ hi
  have heq : inner Real x (c.normal i) - c.offset i - inner Real x (q i) =
      inner Real x (c.normal i - q i) - c.offset i := by
    rw [inner_sub_right]
    ring
  rw [heq] at hmargin
  have hinner : |inner Real x (q i)| ≤ 3*M*|eps| := by
    calc
      |inner Real x (q i)| ≤ |inner Real x (c.normal i - q i) - c.offset i| := hmargin
      _ ≤ |inner Real x (c.normal i - q i)| + |c.offset i| := abs_sub _ _
      _ ≤ norm x * norm (c.normal i - q i) + M*|eps| :=
        add_le_add (abs_real_inner_le_norm _ _) (hoff i)
      _ ≤ 2*(M*|eps|) + M*|eps| := by
        have : norm x * norm (c.normal i - q i) ≤ 2 * (M * |eps|) :=
          mul_le_mul hnorm.2 (hnormal i) (norm_nonneg _) (by norm_num)
        linarith
      _ = 3*M*|eps| := by ring
  have hr : 0 < norm x := lt_trans (by norm_num) hnorm.1
  have hinv : (norm x)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hr (by norm_num : (0 : Real) < 2)]
    linarith [hnorm.1]
  have hdir : |inner Real (direction x) (q i)| ≤ 6*M*|eps| := by
    rw [direction, real_inner_smul_left, abs_mul, abs_inv,
      abs_of_nonneg (norm_nonneg x)]
    calc
      (norm x)⁻¹ * |inner Real x (q i)| ≤ 2*(3*M*|eps|) :=
        mul_le_mul hinv hinner (abs_nonneg _) (by norm_num)
      _ = 6*M*|eps| := by ring
  exact ⟨hband.1, hband.2, i, hdir⟩
end SoberonConvexBody.ShellBounds
