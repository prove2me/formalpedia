-- Prove2me | solution 1 for PrimeGap186.trial_logarithmic_moment_bounds
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T13:50:32.368014+00:00
-- url     : https://prove2.me/submissions/6e5e43e5-ea7f-4711-84ce-393d950785e5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_1a.hex_a4.Thm_PrimeGap186_trial_polynomial_cell_error
import Theorems.hex_df.hex_88.Thm_PrimeGap186_trial_geometric64_energy_bounds
open MeasureTheory Set PrimeGap186
private lemma rounded64 (d a : ℝ) (hd : 0 ≤ d) (he : |d-a| ≤ 7 * (1/2:ℝ)^64) :
    max 0 ((((⌊(2:ℝ)^64 * a⌋:ℤ):ℝ) - 7) / 2^64) ≤ d ∧
    d ≤ (((⌊(2:ℝ)^64 * a⌋:ℤ):ℝ) + 8) / 2^64 := by
  have l := Int.floor_le ((2:ℝ)^64*a)
  have u := Int.lt_floor_add_one ((2:ℝ)^64*a)
  obtain ⟨hl,hu⟩ := abs_le.mp he
  rw [max_le_iff,div_le_iff₀ (by norm_num : (0:ℝ) < 2^64),le_div_iff₀ (by norm_num : (0:ℝ) < 2^64)]
  exact ⟨⟨hd,by linarith⟩,by linarith⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem solution :
    let D := fun (k : ℕ) (j : Fin 98264) =>
      let f := fun x : ℝ => if x ≤ k then (1:ℝ) else
        1 - Real.log (x/k) + if x ≤ 2*(k:ℝ) then 0 else
          ∫ u in 2*(k:ℝ)..x, Real.log ((u-k)/k) / u
      (trialMesh : ℝ) * (if j.val < k then 1 else ∫ x in (j.val:ℝ)..(j.val:ℝ)+1, f x)
    let K := fun t : ℕ => if t ≤ 89196 then 68225 else if t ≤ 95598 then 49152 else 46580
    let T := fun j : Fin 98264 => (trialCellMidpoint j.val : ℝ)
    let A := fun (w : ℕ → Fin 98264 → ℝ) (k : ℕ) (j : Fin 98264) =>
      w k j * (trialProfileValue j.val : ℝ) ^ 2
    let C := fun (r : ℕ) (s : Fin 11) =>
      (trialRadialPolynomial s).eval₂ (Rat.castHom ℝ)
        (((r : ℝ) + 20) * (trialMesh : ℝ) - 9 / 10)
    let M := fun (a : Fin 98264 → ℝ) =>
      Nat.rec (motive := fun _ => ℕ → Multiset ℕ → ℝ)
        (fun r s => if r = 0 then (s.map (fun _ => (0:ℝ))).prod else 0)
        (fun _ m r s => ∑ j : Fin 98264 with j.val ≤ r, a j *
          (s.antidiagonal.map (fun p =>
            (p.1.map (fun e => T j ^ e)).prod * m (r - j.val) p.2)).sum) 40
    let G := fun w : ℕ → Fin 98264 → ℝ =>
      ∑ r ∈ Finset.range 98264, ∑ b, ∑ e, C r b * C r e *
        M (A w (K r)) r (trialAngularSignature b + trialAngularSignature e)
    ∃ L U : ℕ → Fin 98264 → ℝ,
      (∀ k ∈ ({68225,49152,46580} : Finset ℕ), ∀ j,
         0 ≤ L k j ∧ L k j ≤ D k j ∧ D k j ≤ U k j) ∧
      (23685317816 : ℝ) / (10 : ℝ) ^ 24 * trialPhysicalNormalizer ≤ G L ∧
      G U ≤ (23685317890 : ℝ) / (10 : ℝ) ^ 24 * trialPhysicalNormalizer := by
  intro D K T A C M G
  let B := fun (k : ℕ) (j : Fin 98264) =>
      let R := fun t : ℝ => (∑ i ∈ Finset.range 64, (1-t/(2*(k:ℝ)))^i) / (2*(k:ℝ))
      let P := fun t : ℝ => ∫ u in (k:ℝ)..t, R u
      let Q := fun t : ℝ => ∫ u in 2*(k:ℝ)..t, P (u-k) * R u
      let a := ∫ x in (j.val:ℝ)..(j.val:ℝ)+1,
        1 - P x + if 2*k ≤ j.val then Q x else 0
      (⌊(2:ℝ)^64 * a⌋ : ℤ)
  let L := fun (k : ℕ) (j : Fin 98264) => (trialMesh:ℝ) *
      (if j.val < k then 1 else max 0 (((B k j:ℝ) - 7) / 2^64))
  let U := fun (k : ℕ) (j : Fin 98264) => (trialMesh:ℝ) *
      (if j.val < k then 1 else ((B k j:ℝ) + 8) / 2^64)
  refine ⟨L,U,?_,?_⟩
  case refine_2 =>
    have cert := trial_geometric64_energy_bounds
    dsimp only [G,M,A,K,T,C,L,U,B]
    dsimp only at cert
    exact cert
  intro k hk j
  have hpos : 0 < k := by simp at hk;omega
  have htop : 2*(j.val+1) ≤ 5*k := by
    have := j.isLt
    simp at hk
    omega
  have h := trial_polynomial_cell_error k j.val 64 hpos htop
  have hm : 0 < (trialMesh:ℝ) := by norm_num [trialMesh]
  by_cases hj : j.val < k
  · simp [L,U,D,hj,hm.le]
  · simp only [if_neg hj] at h
    obtain ⟨hl,hu⟩ := rounded64 _ _ h.1 h.2
    unfold L D U
    simp only [if_neg hj]
    exact ⟨mul_nonneg hm.le (le_max_left _ _),mul_le_mul_of_nonneg_left hl hm.le,
      mul_le_mul_of_nonneg_left hu hm.le⟩
