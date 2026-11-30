-- Prove2me | solution 1 for Auto.chain_variation_rpow_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:06:52.088137+00:00
-- url     : https://prove2.me/submissions/aa6c6294-fc56-4b86-8f02-a8029eca9c75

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
public import Theorems.hex_dc.hex_be.Thm_Auto_pointwise_decay_sum_bound
public import Theorems.hex_79.hex_8f.Thm_Auto_sorted_pointwise_decay
public import Theorems.hex_ca.hex_9b.Thm_Auto_sum_decreasingSort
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
    {J : ℕ} (a : ℕ → B) (N : Fin (J + 1) → ℕ)
    (hN : StrictMono N) (hNpos : ∀ j, 0 < N j)
    {r0 D r : ℝ} (hr0 : 2 ≤ r0) (hD : 0 ≤ D) (hr : r0 < r)
    (hjump : ∀ (L : ℕ), 1 ≤ L → ∀ (M : Fin (L + 1) → ℕ),
      StrictMono M → (∀ q, 0 < M q) →
      (∑ q : Fin L, ‖a (M q.succ) - a (M q.castSucc)‖ ^ (2 : ℕ)) ≤
        D * (L : ℝ) ^ (1 - 2 / r0)) :
    (∑ j : Fin J, ‖a (N j.succ) - a (N j.castSucc)‖ ^ r) ≤
      (2 ^ (1 - 1 / r0) * √D) ^ r * (r / (r - r0)) := by
  let d : Fin J → ℝ := fun j ↦ ‖a (N j.succ) - a (N j.castSucc)‖
  let C : ℝ := 2 ^ (1 - 1 / r0) * √D
  have hr0pos : 0 < r0 := by linarith
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hpoint (i : Fin J) :
      d (decreasingSort d i) ≤ C * ((i.val + 1 : ℕ) : ℝ) ^ (-1 / r0) := by
    simpa [d, C] using sorted_pointwise_decay a N hN hNpos hr0 hD hjump i
  have hsum := pointwise_decay_sum_bound hC hr0pos hr
    (fun i ↦ norm_nonneg _) hpoint
  calc
    (∑ j : Fin J, ‖a (N j.succ) - a (N j.castSucc)‖ ^ r) = ∑ j, d j ^ r := rfl
    _ = ∑ i, d (decreasingSort d i) ^ r := (sum_decreasingSort d (fun j ↦ d j ^ r)).symm
    _ ≤ C ^ r * (r / (r - r0)) := hsum
    _ = (2 ^ (1 - 1 / r0) * √D) ^ r * (r / (r - r0)) := by rfl
end Auto
