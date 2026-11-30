-- Prove2me | solution 1 for mul_card_le_of_strictMonoOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:20.197985+00:00
-- url     : https://prove2.me/submissions/212e678e-5e90-439f-bc72-d481ec6d73a4

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex MeasureTheory
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
theorem _root_.solution {f : ℝ → ℝ} {b α : ℝ} (hb : 0 ≤ b)
    (hf : StrictMonoOn f (Icc 0 b)) (hf0 : f 0 = 0) (hα0 : 0 < α) (hα : α < 2 * Real.pi)
    (s : Finset ℝ) (hs : ∀ t ∈ s, t ∈ Ioo 0 b ∧ exp (f t * I) = exp (α * I)) :
    α * s.card ≤ f b := by
  have hpi := Real.pi_pos
  have hb0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb⟩
  have hbb : b ∈ Icc 0 b := ⟨hb, le_rfl⟩
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
    rw [← hf0]; exact hf.monotoneOn hb0 hbb hb
  -- each crossing value is `α + 2π j` with `j ∈ ℕ`
  have hval : ∀ t ∈ s, ∃ j : ℕ, f t = α + 2 * Real.pi * j := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := hs t ht
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 ht2
    have him := congrArg Complex.im hj
    simp at him
    have hpos : 0 < f t := by
      rw [← hf0]; exact hf hb0 ⟨ht1.1.le, ht1.2.le⟩ ht1.1
    have hj0 : 0 ≤ j := by
      by_contra hneg
      have : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.mpr (not_le.1 hneg)
      nlinarith
    refine ⟨j.toNat, ?_⟩
    rw [him]
    have : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj0
    rw [this]; ring
  have hle : ∀ t ∈ s, f t ≤ f b := fun t ht =>
    hf.monotoneOn ⟨(hs t ht).1.1.le, (hs t ht).1.2.le⟩ hbb (hs t ht).1.2.le
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨j₀, hj₀⟩ := hval t₀ ht₀
  have hαb : α ≤ f b := by
    have := hle t₀ ht₀; rw [hj₀] at this; nlinarith [(Nat.cast_nonneg j₀ : (0 : ℝ) ≤ j₀)]
  set J := ⌊(f b - α) / (2 * Real.pi)⌋₊ with hJ
  have hJle : (J : ℝ) ≤ (f b - α) / (2 * Real.pi) := Nat.floor_le (div_nonneg (by linarith) (by positivity))
  have hcard : s.card ≤ J + 1 := by
    have : s.card ≤ (Finset.range (J + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun t => ⌊(f t - α) / (2 * Real.pi)⌋₊) ?_ ?_
      · intro t ht
        obtain ⟨j, hj⟩ := hval t ht
        simp only [Finset.coe_range, Set.mem_Iio]
        have h1 : (f t - α) / (2 * Real.pi) = j := by rw [hj]; field_simp; ring
        rw [h1, Nat.floor_natCast, Nat.lt_succ_iff]
        apply Nat.le_floor
        rw [← h1]
        gcongr
        exact hle t ht
      · intro t ht t' ht' htt
        obtain ⟨j, hj⟩ := hval t ht
        obtain ⟨j', hj'⟩ := hval t' ht'
        have h1 : (f t - α) / (2 * Real.pi) = j := by rw [hj]; field_simp; ring
        have h2 : (f t' - α) / (2 * Real.pi) = j' := by rw [hj']; field_simp; ring
        simp only [h1, h2, Nat.floor_natCast] at htt
        have : f t = f t' := by rw [hj, hj', htt]
        exact hf.injOn ⟨(hs t ht).1.1.le, (hs t ht).1.2.le⟩
          ⟨(hs t' ht').1.1.le, (hs t' ht').1.2.le⟩ this
    simpa using this
  have h2J : 2 * Real.pi * J ≤ f b - α := by
    rw [le_div_iff₀ (by positivity)] at hJle; linarith
  calc α * s.card ≤ α * (J + 1) := by gcongr; exact_mod_cast hcard
    _ = α * J + α := by ring
    _ ≤ 2 * Real.pi * J + α := by gcongr
    _ ≤ f b := by linarith
