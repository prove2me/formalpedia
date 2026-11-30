-- Prove2me | solution 2 for Auto.selected_energy_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:00:26.52761+00:00
-- url     : https://prove2.me/submissions/05961d4f-7678-409e-acc8-ed43e716c854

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
public import Theorems.hex_37.hex_ea.Thm_Auto_doubledEndpoint_strictMono
public import Theorems.hex_fd.hex_8f.Thm_Auto_selected_energy_le_doubled_energy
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
    {J k : ℕ} (a : ℕ → B) (N : Fin (J + 1) → ℕ)
    (hN : StrictMono N) (hNpos : ∀ j, 0 < N j)
    {r0 D : ℝ} (hr0 : 2 ≤ r0) (hD : 0 ≤ D)
    (hjump : ∀ (L : ℕ), 1 ≤ L → ∀ (M : Fin (L + 1) → ℕ),
      StrictMono M → (∀ q, 0 < M q) →
      (∑ q : Fin L, ‖a (M q.succ) - a (M q.castSucc)‖ ^ (2 : ℕ)) ≤
        D * (L : ℝ) ^ (1 - 2 / r0))
    (e : Fin k → Fin J) (hk : 0 < k)
    (hgap : ∀ i j, i < j → (e i).val + 1 < (e j).val) :
    (∑ i, ‖a (N (e i).succ) - a (N (e i).castSucc)‖ ^ (2 : ℕ)) ≤
      D * ((k * 2 : ℕ) : ℝ) ^ (1 - 2 / r0) := by
  let M : Fin (k * 2 - 1 + 1) → ℕ := fun q ↦
    doubledEndpoint N e (Fin.cast (by omega) q)
  have hM : StrictMono M := by
    intro q q' hqq'
    apply doubledEndpoint_strictMono N hN e hgap
    simpa [M] using hqq'
  have hMpos : ∀ q, 0 < M q := by
    intro q
    unfold M doubledEndpoint
    split
    · exact hNpos _
    · exact hNpos _
  have hj := hjump (k * 2 - 1) (by omega) M hM hMpos
  have henergy :
      (∑ q : Fin (k * 2 - 1), ‖a (M q.succ) - a (M q.castSucc)‖ ^ (2 : ℕ)) =
        ∑ q, ‖a (doubledEndpoint N e (allJumpEnd hk q)) -
          a (doubledEndpoint N e (allJumpStart hk q))‖ ^ (2 : ℕ) := by
    apply Finset.sum_congr rfl
    intro q _
    have hstart : Fin.cast (by omega) q.castSucc = allJumpStart hk q := by
      apply Fin.ext
      simp [allJumpStart]
    have hend : Fin.cast (by omega) q.succ = allJumpEnd hk q := by
      apply Fin.ext
      simp [allJumpEnd]
    simp only [M]
    rw [hstart, hend]
  have halpha : 0 ≤ 1 - 2 / r0 := by
    have hr0pos : 0 < r0 := by linarith
    rw [sub_nonneg]
    rw [div_le_iff₀ hr0pos]
    linarith
  have hpow : ((k * 2 - 1 : ℕ) : ℝ) ^ (1 - 2 / r0) ≤
      ((k * 2 : ℕ) : ℝ) ^ (1 - 2 / r0) := by
    apply Real.rpow_le_rpow (by positivity)
    · exact_mod_cast (Nat.sub_le _ _)
    · exact halpha
  calc
    (∑ i, ‖a (N (e i).succ) - a (N (e i).castSucc)‖ ^ (2 : ℕ)) ≤
        ∑ q, ‖a (doubledEndpoint N e (allJumpEnd hk q)) -
          a (doubledEndpoint N e (allJumpStart hk q))‖ ^ (2 : ℕ) :=
      selected_energy_le_doubled_energy a N e hk
    _ = ∑ q : Fin (k * 2 - 1),
        ‖a (M q.succ) - a (M q.castSucc)‖ ^ (2 : ℕ) := henergy.symm
    _ ≤ D * ((k * 2 - 1 : ℕ) : ℝ) ^ (1 - 2 / r0) := hj
    _ ≤ D * ((k * 2 : ℕ) : ℝ) ^ (1 - 2 / r0) := by gcongr
end Auto
