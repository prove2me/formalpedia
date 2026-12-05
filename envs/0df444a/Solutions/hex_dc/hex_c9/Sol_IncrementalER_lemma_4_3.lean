-- Prove2me | solution 1 for IncrementalER.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T22:57:28.354416+00:00
-- url     : https://prove2.me/submissions/2f6b8bc4-9de6-4870-8fd5-a949fc9fda4a

import Mathlib
import Definitions.hex_e8.hex_7b.Def_IncrementalER_mwuWeight

namespace IERAux

open IncrementalER

lemma exp_quad {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le hx
  have := (abs_le.mp h).2
  linarith

lemma Wpos {V : Type*} [Fintype V] [Nonempty V] (η : ℝ) (g : ℕ → V → ℝ) (t : ℕ) :
    0 < ∑ u, mwuWeight η g t u :=
  Finset.sum_pos (fun u _ => Real.exp_pos _) Finset.univ_nonempty

lemma dist_nonneg {V : Type*} [Fintype V] [Nonempty V] (η : ℝ) (g : ℕ → V → ℝ) (t : ℕ) (u : V) :
    0 ≤ mwuDist η g t u :=
  div_nonneg (Real.exp_pos _).le (Wpos η g (t - 1)).le

lemma dist_sum {V : Type*} [Fintype V] [Nonempty V] (η : ℝ) (g : ℕ → V → ℝ) (t : ℕ) :
    ∑ u, mwuDist η g t u = 1 := by
  unfold mwuDist
  rw [← Finset.sum_div, div_self (Wpos η g (t - 1)).ne']

end IERAux

open IncrementalER

theorem solution {V : Type*} [Fintype V] [Nonempty V] (T : ℕ) (hT : 1 ≤ T) (ρ α η : ℝ)
    (hρ : 0 < ρ) (hη : 0 < η) (hηρ : 2 * ρ * η ≤ 1) (g : ℕ → V → ℝ)
    (hwidth : ∀ t ∈ Finset.Icc 1 T, ∀ v, |g t v| ≤ ρ)
    (horacle : ∀ t ∈ Finset.Icc 1 T, ∑ v, mwuDist η g t v * g t v ≤ α) (v : V) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, g t v ≤
      α + η * ρ ^ 2 + Real.log (Fintype.card V) / (η * T) := by
  set D := η * α + η ^ 2 * ρ ^ 2 with hD
  set W := fun t => ∑ u, mwuWeight η g t u with hW
  have hWpos : ∀ t, 0 < W t := fun t => IERAux.Wpos η g t
  have hηρ1 : η * ρ ≤ 1 := by nlinarith
  have hstep : ∀ t ∈ Finset.Icc 1 T, W t ≤ W (t - 1) * Real.exp D := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    have htmem : m + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ht
    have hweight : ∀ u, mwuWeight η g (m + 1) u = mwuWeight η g m u * Real.exp (η * g (m + 1) u) := by
      intro u
      unfold mwuWeight
      rw [← Real.exp_add, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      ring_nf
    show (∑ u, mwuWeight η g (m + 1) u) ≤ (∑ u, mwuWeight η g m u) * Real.exp D
    have hWm : (0 : ℝ) < ∑ u, mwuWeight η g m u := IERAux.Wpos η g m
    have hratio : (∑ u, mwuWeight η g (m + 1) u)
        = (∑ u, mwuWeight η g m u) * ∑ u, mwuDist η g (m + 1) u * Real.exp (η * g (m + 1) u) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _
      rw [hweight u]
      unfold mwuDist
      rw [Nat.add_sub_cancel]
      field_simp
    rw [hratio]
    apply mul_le_mul_of_nonneg_left _ hWm.le
    calc ∑ u, mwuDist η g (m + 1) u * Real.exp (η * g (m + 1) u)
        ≤ ∑ u, mwuDist η g (m + 1) u * (1 + η * g (m + 1) u + (η * g (m + 1) u) ^ 2) := by
          apply Finset.sum_le_sum; intro u _
          apply mul_le_mul_of_nonneg_left _ (IERAux.dist_nonneg η g (m + 1) u)
          apply IERAux.exp_quad
          rw [abs_mul, abs_of_pos hη]
          nlinarith [hwidth (m + 1) htmem u, abs_nonneg (g (m + 1) u)]
      _ = 1 + η * (∑ u, mwuDist η g (m + 1) u * g (m + 1) u)
            + η ^ 2 * (∑ u, mwuDist η g (m + 1) u * (g (m + 1) u) ^ 2) := by
          have e1 : ∀ u, mwuDist η g (m + 1) u * (1 + η * g (m + 1) u + (η * g (m + 1) u) ^ 2)
              = mwuDist η g (m + 1) u + η * (mwuDist η g (m + 1) u * g (m + 1) u)
                + η ^ 2 * (mwuDist η g (m + 1) u * (g (m + 1) u) ^ 2) := fun u => by ring
          rw [Finset.sum_congr rfl (fun u _ => e1 u), Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, IERAux.dist_sum η g (m + 1)]
      _ ≤ 1 + η * α + η ^ 2 * ρ ^ 2 := by
          have ho := horacle (m + 1) htmem
          have hg2 : ∑ u, mwuDist η g (m + 1) u * (g (m + 1) u) ^ 2 ≤ ρ ^ 2 := by
            calc ∑ u, mwuDist η g (m + 1) u * (g (m + 1) u) ^ 2
                ≤ ∑ u, mwuDist η g (m + 1) u * ρ ^ 2 := by
                  apply Finset.sum_le_sum; intro u _
                  apply mul_le_mul_of_nonneg_left _ (IERAux.dist_nonneg η g (m + 1) u)
                  nlinarith [abs_le.mp (hwidth (m + 1) htmem u), hρ]
              _ = ρ ^ 2 := by rw [← Finset.sum_mul, IERAux.dist_sum η g (m + 1), one_mul]
          nlinarith [mul_le_mul_of_nonneg_left ho hη.le]
      _ ≤ Real.exp D := by rw [hD]; nlinarith [Real.add_one_le_exp (η * α + η ^ 2 * ρ ^ 2)]
  have hind : ∀ t, t ≤ T → W t ≤ W 0 * Real.exp ((t : ℝ) * D) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hs := hstep (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hk⟩)
      simp only [Nat.add_sub_cancel] at hs
      calc W (k + 1) ≤ W k * Real.exp D := hs
        _ ≤ W 0 * Real.exp ((k : ℝ) * D) * Real.exp D :=
            mul_le_mul_of_nonneg_right (ih (by omega)) (Real.exp_pos _).le
        _ = W 0 * Real.exp (((k + 1 : ℕ) : ℝ) * D) := by rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf
  have hW0 : W 0 = (Fintype.card V : ℝ) := by rw [hW]; unfold mwuWeight; simp
  have hcardpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hlb : Real.exp (η * ∑ s ∈ Finset.Icc 1 T, g s v) ≤ W T := by
    rw [hW]
    have := Finset.single_le_sum (f := fun u => mwuWeight η g T u)
      (fun u _ => (Real.exp_pos (η * ∑ s ∈ Finset.Icc 1 T, g s u)).le) (Finset.mem_univ v)
    simpa [mwuWeight] using this
  have hchain : Real.exp (η * ∑ s ∈ Finset.Icc 1 T, g s v)
      ≤ (Fintype.card V : ℝ) * Real.exp ((T : ℝ) * D) := by
    rw [← hW0]; exact le_trans hlb (hind T le_rfl)
  have hlog : η * ∑ s ∈ Finset.Icc 1 T, g s v ≤ Real.log (Fintype.card V) + (T : ℝ) * D := by
    have h1 := Real.log_le_log (Real.exp_pos _) hchain
    rw [Real.log_exp, Real.log_mul hcardpos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    linarith
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have expand : α + η * ρ ^ 2 + Real.log (Fintype.card V) / (η * T)
      = (Real.log (Fintype.card V) + (T : ℝ) * D) / (η * T) := by
    rw [hD]; field_simp; ring
  rw [expand, le_div_iff₀ (by positivity : (0 : ℝ) < η * T)]
  have he : (1 / (T : ℝ)) * (∑ t ∈ Finset.Icc 1 T, g t v) * (η * T)
      = η * ∑ s ∈ Finset.Icc 1 T, g s v := by field_simp
  rw [he]; exact hlog
