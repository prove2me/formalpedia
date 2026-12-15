-- Prove2me | solution 1 for DualMirrorAlloc.pivot_bound
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-15T19:34:08.764486+00:00
-- url     : https://prove2.me/submissions/36b883bb-cf38-456a-b333-ba5195892f45

import Mathlib
import Definitions.hex_fb.hex_79.Def_DualMirrorAlloc_Model

open DualMirrorAlloc

theorem solution {S : Type*} {d m : ℕ}
    (R : Requests S d m) (ρ : Fin m → ℝ) (hmodel : IsModel R ρ)
    (fbar bbar : ℝ) (hA1 : Assumption1 R fbar bbar)
    (act : S → (Fin m → ℝ) → (Fin d → ℝ)) (md : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (mu₁ : Fin m → ℝ) (T : ℕ) (γ : Fin T → S)
    (hτ : tauA R ρ act md mu₁ bbar γ < T) :
    ∃ j, ρ j * T ≤ consumed R ρ act md mu₁ γ (tauA R ρ act md mu₁ bbar γ) j + bbar ∧
      ∑ t : Fin T with t.val < tauA R ρ act md mu₁ bbar γ,
          wFn R ρ act md mu₁ γ t (Pi.single j (fbar / ρ j)) ≤
        fbar / ρ j * bbar - fbar * (T - (tauA R ρ act md mu₁ bbar γ : ℝ)) := by
  have hex : ∃ t, t < T ∧ ∃ j, ρ j * T ≤ consumed R ρ act md mu₁ γ t j + bbar := by
    by_contra hno
    have hEq : tauA R ρ act md mu₁ bbar γ = T := by
      simp [tauA, hno]
    omega
  have htau_eq : tauA R ρ act md mu₁ bbar γ = Nat.find hex := by
    simp [tauA, hex]
  obtain ⟨_, j, hj⟩ := Nat.find_spec hex
  rw [← htau_eq] at hj
  refine ⟨j, hj, ?_⟩
  set τ := tauA R ρ act md mu₁ bbar γ
  have hcard : (Finset.univ.filter (fun t : Fin T => t.val < τ)).card = τ := by
    rw [Finset.card_bij (t := Finset.range τ) (fun t _ => t.val)
      (fun t ht => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact Finset.mem_range.mpr ht)
      (fun t₁ _ t₂ _ h => Fin.ext h)
      (fun n hn => ⟨⟨n, lt_trans (Finset.mem_range.mp hn) hτ⟩, by
        simp [Finset.mem_range.mp hn], rfl⟩)]
    exact Finset.card_range τ
  have hsum :
      ∑ t : Fin T with t.val < τ, wFn R ρ act md mu₁ γ t (Pi.single j (fbar / ρ j)) =
        fbar / ρ j * ((τ : ℝ) * ρ j - consumed R ρ act md mu₁ γ τ j) := by
    have hterm : ∀ t : Fin T,
        wFn R ρ act md mu₁ γ t (Pi.single j (fbar / ρ j)) =
          fbar / ρ j * (ρ j - R.b (γ t) (played R ρ act md mu₁ γ t) j) := by
      intro t
      simp [wFn, dotProduct, Pi.single_apply]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      hcard]
    congr 1
    simp [consumed, Finset.sum_apply]
  rw [hsum]
  have hρpos : 0 < ρ j := hmodel.rho_pos j
  have hρne : ρ j ≠ 0 := ne_of_gt hρpos
  have hcoeff : 0 ≤ fbar / ρ j := div_nonneg hA1.1 (le_of_lt hρpos)
  have hinner : (τ : ℝ) * ρ j - consumed R ρ act md mu₁ γ τ j ≤ bbar - ρ j * ((T : ℝ) - τ) := by
    linarith
  calc
    fbar / ρ j * ((τ : ℝ) * ρ j - consumed R ρ act md mu₁ γ τ j)
        ≤ fbar / ρ j * (bbar - ρ j * ((T : ℝ) - τ)) := mul_le_mul_of_nonneg_left hinner hcoeff
    _ = fbar / ρ j * bbar - fbar * ((T : ℝ) - τ) := by
        field_simp [hρne]
