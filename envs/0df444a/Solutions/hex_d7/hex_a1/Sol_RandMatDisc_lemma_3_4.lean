-- Prove2me | solution 1 for RandMatDisc.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-27T08:46:41.914742+00:00
-- url     : https://prove2.me/submissions/2b951b07-68b1-49af-ae9d-186895eb0e89

import Mathlib
import Definitions.hex_3c.hex_2f.Def_RandMatDisc_capCount

/-! Lemma 3.4 (ball containment). `K_q(v)` is compact and convex. If `‖x‖ ≤ qt` and `x ∉ K_q`, a
linear functional `⟨w, ·⟩` separates `x` from `K_q`. The cap hypothesis at `u = w/‖w‖` gives `m = ⌈q⌉`
indices with `⟨w, vᵢ⟩ ≥ ‖w‖t`; weight `q/m` on each gives `y ∈ K_q` with `⟨w, y⟩ ≥ ‖w‖qt ≥ ⟨w, x⟩`,
contradicting the separation. -/

open RandMatDisc

theorem solution {D N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin D)) (t q : ℝ) (ht : 0 ≤ t)
    (hq : 0 ≤ q) (hcap : ∀ u : EuclideanSpace ℝ (Fin D), ‖u‖ = 1 → ⌈q⌉₊ ≤ capCount u v t) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) (q * t) ⊆ Kq v q := by
  have hconv : Convex ℝ (Kq v q) := by
    rintro y ⟨a, ha, hs, rfl⟩ z ⟨b, hb, hs', rfl⟩ α β hα hβ hαβ
    refine ⟨fun i => α * a i + β * b i, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · nlinarith [ha i, hb i]
    · nlinarith [ha i, hb i]
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; nlinarith
    · simp only [Finset.smul_sum, add_smul, smul_smul, Finset.sum_add_distrib]
  have hclosed : IsClosed (Kq v q) := by
    let S : Set (Fin N → ℝ) := {a | (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧ ∑ i, a i ≤ q}
    have hS : IsCompact S := by
      have hb : S ⊆ Set.Icc 0 1 := fun a ha => ⟨fun i => (ha.1 i).1, fun i => (ha.1 i).2⟩
      refine isCompact_Icc.of_isClosed_subset ?_ hb
      refine IsClosed.inter ?_ ?_
      · have he : {a : Fin N → ℝ | ∀ i, 0 ≤ a i ∧ a i ≤ 1} =
            ⋂ i, ({a : Fin N → ℝ | 0 ≤ a i} ∩ {a | a i ≤ 1}) := by
          ext a; simp [Set.mem_iInter]
        show IsClosed {a : Fin N → ℝ | ∀ i, 0 ≤ a i ∧ a i ≤ 1}
        rw [he]
        exact isClosed_iInter fun i => (isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_le (continuous_apply i) continuous_const)
      · exact isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    have hK : Kq v q = (fun a : Fin N → ℝ => ∑ i, a i • v i) '' S := by
      ext y; simp [Kq, S, and_assoc]
    rw [hK]
    exact (hS.image (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).smul continuous_const)).isClosed
  intro x hx
  by_contra hxK
  obtain ⟨f, u0, hf, hfx⟩ := geometric_hahn_banach_closed_point hconv hclosed hxK
  set w := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D))).symm f
  have hfw : ∀ y, f y = inner ℝ w y := fun y => by
    simp [w, InnerProductSpace.toDual_symm_apply]
  have h0 : (0 : EuclideanSpace ℝ (Fin D)) ∈ Kq v q :=
    ⟨0, fun i => ⟨le_rfl, zero_le_one⟩, by simpa using hq, by simp⟩
  have hw : w ≠ 0 := by
    intro hw0
    have := hf 0 h0
    rw [hfw, hw0, inner_zero_left] at hfx
    rw [map_zero] at this
    linarith
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  -- the cap hypothesis at u = w / ‖w‖
  set m := ⌈q⌉₊
  have hm := hcap (‖w‖⁻¹ • w) (norm_smul_inv_norm hw)
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hm
  have hcapS : ∀ i ∈ S', ‖w‖ * t ≤ inner ℝ w (v i) := fun i hi => by
    have := (Finset.mem_filter.mp (hS'sub hi)).2
    rw [inner_smul_left] at this
    simp only [conj_trivial] at this
    rw [inv_mul_eq_div, le_div_iff₀ hwn] at this
    linarith
  have hqm : (m : ℝ) * (q / m) = q := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have : q ≤ 0 := Nat.ceil_eq_zero.mp h
      rw [h]; simp; linarith
    · field_simp
  let a : Fin N → ℝ := fun i => if i ∈ S' then q / m else 0
  have hqm1 : q / m ≤ 1 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h]; simp
    · rw [div_le_one (by exact_mod_cast h)]; exact Nat.le_ceil q
  have hsum : ∀ g : Fin N → ℝ, ∑ i, a i * g i = q / m * ∑ i ∈ S', g i := fun g => by
    simp only [a, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  have hy : (∑ i, a i • v i) ∈ Kq v q := by
    refine ⟨a, fun i => ?_, ?_, rfl⟩
    · by_cases hi : i ∈ S' <;> simp [a, hi, hqm1, div_nonneg hq (Nat.cast_nonneg _)]
    · have := hsum (fun _ => 1)
      simp only [mul_one, Finset.sum_const, hS'card, nsmul_eq_mul] at this
      rw [this, mul_comm, hqm]
  have hfy := hf _ hy
  rw [hfw, inner_sum] at hfy
  simp only [inner_smul_right] at hfy
  rw [hsum] at hfy
  have hlow : q / m * ∑ i ∈ S', ‖w‖ * t ≤ q / m * ∑ i ∈ S', inner ℝ w (v i) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcapS) (div_nonneg hq (Nat.cast_nonneg _))
  rw [Finset.sum_const, hS'card, nsmul_eq_mul, ← mul_assoc, mul_comm (q / m), hqm] at hlow
  have hxn : ‖x‖ ≤ q * t := mem_closedBall_zero_iff.mp hx
  have hup : inner ℝ w x ≤ ‖w‖ * (q * t) :=
    (real_inner_le_norm w x).trans (mul_le_mul_of_nonneg_left hxn hwn.le)
  rw [hfw] at hfx
  nlinarith
