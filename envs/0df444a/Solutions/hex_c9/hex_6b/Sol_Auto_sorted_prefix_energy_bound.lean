-- Prove2me | solution 1 for Auto.sorted_prefix_energy_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:03:19.022891+00:00
-- url     : https://prove2.me/submissions/0b6e4c91-0b0c-43c9-8abb-042a3ecb79f1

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
public import Theorems.hex_1b.hex_d0.Thm_Auto_even_orderEmb_gap
public import Theorems.hex_42.hex_66.Thm_Auto_odd_orderEmb_gap
public import Theorems.hex_26.hex_f9.Thm_Auto_finset_selected_energy_bound
public import Theorems.hex_bd.hex_73.Thm_Auto_sortedPrefix_card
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
    {r0 D : ℝ} (hr0 : 2 ≤ r0) (hD : 0 ≤ D)
    (hjump : ∀ (L : ℕ), 1 ≤ L → ∀ (M : Fin (L + 1) → ℕ),
      StrictMono M → (∀ q, 0 < M q) →
      (∑ q : Fin L, ‖a (M q.succ) - a (M q.castSucc)‖ ^ (2 : ℕ)) ≤
        D * (L : ℝ) ^ (1 - 2 / r0))
    (m : Fin J) :
    (∑ j ∈ sortedPrefix
        (fun j ↦ ‖a (N j.succ) - a (N j.castSucc)‖) m,
      ‖a (N j.succ) - a (N j.castSucc)‖ ^ (2 : ℕ)) ≤
      2 * D * ((2 * (m.val + 1) : ℕ) : ℝ) ^ (1 - 2 / r0) := by
  let d : Fin J → ℝ := fun j ↦ ‖a (N j.succ) - a (N j.castSucc)‖
  let s : Finset (Fin J) := sortedPrefix d m
  let se : Finset (Fin J) := s.filter fun j ↦ j.val % 2 = 0
  let so : Finset (Fin J) := s.filter fun j ↦ j.val % 2 ≠ 0
  have halpha : 0 ≤ 1 - 2 / r0 := by
    have hr0pos : 0 < r0 := by linarith
    rw [sub_nonneg, div_le_iff₀ hr0pos]
    linarith
  have hse := finset_selected_energy_bound a N hN hNpos hr0 hD hjump se (by
    simpa [se, s] using even_orderEmb_gap s)
  have hso := finset_selected_energy_bound a N hN hNpos hr0 hD hjump so (by
    simpa [so, s] using odd_orderEmb_gap s)
  have hs_card : s.card = m.val + 1 := by
    dsimp [s, d]
    exact sortedPrefix_card _ _
  have hse_card : se.card ≤ m.val + 1 := by
    calc
      se.card ≤ s.card := Finset.card_filter_le _ _
      _ = m.val + 1 := hs_card
  have hso_card : so.card ≤ m.val + 1 := by
    calc
      so.card ≤ s.card := Finset.card_filter_le _ _
      _ = m.val + 1 := hs_card
  have hse_base : ((se.card * 2 : ℕ) : ℝ) ≤ ((2 * (m.val + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : se.card * 2 ≤ 2 * (m.val + 1))
  have hso_base : ((so.card * 2 : ℕ) : ℝ) ≤ ((2 * (m.val + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : so.card * 2 ≤ 2 * (m.val + 1))
  have hse_pow : ((se.card * 2 : ℕ) : ℝ) ^ (1 - 2 / r0) ≤
      ((2 * (m.val + 1) : ℕ) : ℝ) ^ (1 - 2 / r0) :=
    Real.rpow_le_rpow (by positivity) hse_base halpha
  have hso_pow : ((so.card * 2 : ℕ) : ℝ) ^ (1 - 2 / r0) ≤
      ((2 * (m.val + 1) : ℕ) : ℝ) ^ (1 - 2 / r0) :=
    Real.rpow_le_rpow (by positivity) hso_base halpha
  have hse' : (∑ j ∈ se, d j ^ (2 : ℕ)) ≤
      D * ((2 * (m.val + 1) : ℕ) : ℝ) ^ (1 - 2 / r0) := by
    exact hse.trans (mul_le_mul_of_nonneg_left hse_pow hD)
  have hso' : (∑ j ∈ so, d j ^ (2 : ℕ)) ≤
      D * ((2 * (m.val + 1) : ℕ) : ℝ) ^ (1 - 2 / r0) := by
    exact hso.trans (mul_le_mul_of_nonneg_left hso_pow hD)
  change (∑ j ∈ s, d j ^ (2 : ℕ)) ≤ _
  calc
    (∑ j ∈ s, d j ^ (2 : ℕ)) =
        (∑ j ∈ se, d j ^ (2 : ℕ)) + ∑ j ∈ so, d j ^ (2 : ℕ) := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun j ↦ j.val % 2 = 0)]
    _ ≤ D * ((2 * (m.val + 1) : ℕ) : ℝ) ^ (1 - 2 / r0) +
        D * ((2 * (m.val + 1) : ℕ) : ℝ) ^ (1 - 2 / r0) := by
      gcongr
    _ = 2 * D * ((2 * (m.val + 1) : ℕ) : ℝ) ^ (1 - 2 / r0) := by ring
end Auto
