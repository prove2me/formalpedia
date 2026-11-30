-- Prove2me | solution 1 for Auto.selected_energy_le_doubled_energy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:59:28.302875+00:00
-- url     : https://prove2.me/submissions/a05d851b-0e8e-4788-bc84-0c4c07bba133

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_8c.hex_b0.Thm_Auto_doubledEndpoint_evenJump
public import Theorems.hex_ae.hex_0a.Thm_Auto_evenJumpPos_injective
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {B : Type*} [SeminormedAddCommGroup B]
    {J k : ℕ} (a : ℕ → B) (N : Fin (J + 1) → ℕ) (e : Fin k → Fin J) (hk : 0 < k) :
    (∑ i, ‖a (N (e i).succ) - a (N (e i).castSucc)‖ ^ (2 : ℕ)) ≤
      ∑ q, ‖a (doubledEndpoint N e (allJumpEnd hk q)) -
        a (doubledEndpoint N e (allJumpStart hk q))‖ ^ (2 : ℕ) := by
  let F : Fin (k * 2 - 1) → ℝ := fun q ↦
    ‖a (doubledEndpoint N e (allJumpEnd hk q)) -
      a (doubledEndpoint N e (allJumpStart hk q))‖ ^ (2 : ℕ)
  have hterm (i : Fin k) :
      ‖a (N (e i).succ) - a (N (e i).castSucc)‖ ^ (2 : ℕ) =
        F (evenJumpPos hk i) := by
    obtain ⟨hstart, hend⟩ := doubledEndpoint_evenJump N e hk i
    simp only [F]
    have hstart' : allJumpStart hk (evenJumpPos hk i) = evenJumpStart hk i := by
      apply Fin.ext
      simp [allJumpStart, evenJumpStart]
    have hend' : allJumpEnd hk (evenJumpPos hk i) = evenJumpEnd hk i := by
      apply Fin.ext
      simp [allJumpEnd, evenJumpEnd]
    rw [hstart', hend', hstart, hend]
  calc
    (∑ i, ‖a (N (e i).succ) - a (N (e i).castSucc)‖ ^ (2 : ℕ)) =
        ∑ i, F (evenJumpPos hk i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hterm i
    _ = ∑ q ∈ Finset.image (evenJumpPos hk) Finset.univ, F q := by
      symm
      apply Finset.sum_image
      intro i hi j hj hij
      exact evenJumpPos_injective hk hij
    _ ≤ ∑ q, F q := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q hq
        simp
      · intro q _ _
        exact sq_nonneg _
    _ = ∑ q, ‖a (doubledEndpoint N e (allJumpEnd hk q)) -
        a (doubledEndpoint N e (allJumpStart hk q))‖ ^ (2 : ℕ) := rfl
end Auto
