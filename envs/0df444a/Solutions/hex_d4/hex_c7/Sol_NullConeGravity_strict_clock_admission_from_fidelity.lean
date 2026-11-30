-- Prove2me | solution 1 for NullConeGravity.strict_clock_admission_from_fidelity
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T00:53:29.042005+00:00
-- url     : https://prove2.me/submissions/be8f9657-72bb-4ac2-8ec6-d672d6b4c85d

import Mathlib

open scoped InnerProductSpace

private theorem fidelity_margin (fidelity energy : ℝ)
    (he : 0 ≤ energy) (hfe : energy < fidelity) (hf : fidelity ≤ 1) :
    0 < Real.sqrt (fidelity * (1 - energy)) - Real.sqrt (energy * (1 - fidelity)) := by
  have hd : energy * (1 - fidelity) < fidelity * (1 - energy) := by nlinarith
  have hn : 0 ≤ energy * (1 - fidelity) := mul_nonneg he (sub_nonneg.mpr hf)
  linarith [(Real.sqrt_lt_sqrt_iff hn).2 hd]


theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (window : Submodule ℂ H) [window.HasOrthogonalProjection]
    (seed witness : H) (unitSeed : ‖seed‖ = 1) (unitWitness : ‖witness‖ = 1)
    (energy : ℝ)
    (leakage : ‖windowᗮ.starProjection witness‖ ^ 2 ≤ energy)
    (strict : energy < ‖inner ℂ witness seed‖ ^ 2) :
    let overlap := ‖inner ℂ witness seed‖ ^ 2
    let margin := Real.sqrt (overlap * (1 - energy)) - Real.sqrt (energy * (1 - overlap))
    0 < margin ∧ margin ^ 2 ≤ ‖window.starProjection seed‖ ^ 2 := by
  intro overlap margin
  let x := ‖window.starProjection seed‖
  let z := ‖windowᗮ.starProjection seed‖
  let y := ‖window.starProjection witness‖
  let w := ‖windowᗮ.starProjection witness‖
  let c := ‖inner ℂ witness seed‖
  let u := x * y + z * w
  let v := z * y - x * w
  have unitSeedParts : x ^ 2 + z ^ 2 = 1 := by
    simpa only [x, z, unitSeed, one_pow] using
      (window.norm_sq_eq_add_norm_sq_starProjection seed).symm
  have unitWitnessParts : y ^ 2 + w ^ 2 = 1 := by
    simpa only [y, w, unitWitness, one_pow] using
      (window.norm_sq_eq_add_norm_sq_starProjection witness).symm
  have split : inner ℂ witness seed =
      inner ℂ (window.starProjection witness) (window.starProjection seed) +
        inner ℂ (windowᗮ.starProjection witness) (windowᗮ.starProjection seed) := by
    have cross1 : inner ℂ (window.starProjection witness) (windowᗮ.starProjection seed) = 0 :=
      (window.mem_orthogonal _).mp (windowᗮ.starProjection_apply_mem seed) _
        (window.starProjection_apply_mem witness)
    have cross2 : inner ℂ (windowᗮ.starProjection witness) (window.starProjection seed) = 0 :=
      (window.mem_orthogonal' _).mp (windowᗮ.starProjection_apply_mem witness) _
        (window.starProjection_apply_mem seed)
    calc
      inner ℂ witness seed =
          inner ℂ (window.starProjection witness + windowᗮ.starProjection witness)
            (window.starProjection seed + windowᗮ.starProjection seed) := by
        rw [window.starProjection_add_starProjection_orthogonal,
          window.starProjection_add_starProjection_orthogonal]
      _ = _ := by simp only [inner_add_left, inner_add_right, cross1, cross2, add_zero, zero_add]
  have overlapBound : c ≤ u := by
    change ‖inner ℂ witness seed‖ ≤ ‖window.starProjection seed‖ *
      ‖window.starProjection witness‖ + ‖windowᗮ.starProjection seed‖ *
        ‖windowᗮ.starProjection witness‖
    rw [split]
    refine (norm_add_le _ _).trans ?_
    rw [mul_comm ‖window.starProjection seed‖, mul_comm ‖windowᗮ.starProjection seed‖]
    exact add_le_add (norm_inner_le_norm (𝕜 := ℂ) _ _) (norm_inner_le_norm (𝕜 := ℂ) _ _)
  have cNonneg : 0 ≤ c := norm_nonneg _
  have cLeOne : c ≤ 1 := by
    simpa only [c, unitWitness, unitSeed, one_mul] using
      norm_inner_le_norm (𝕜 := ℂ) witness seed
  have overlapLeOne : c ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ cNonneg cLeOne 2
  have rotationNorm : u ^ 2 + v ^ 2 = 1 := by
    change (x * y + z * w) ^ 2 + (z * y - x * w) ^ 2 = 1
    calc
      _ = (x ^ 2 + z ^ 2) * (y ^ 2 + w ^ 2) := by ring
      _ = 1 := by rw [unitSeedParts, unitWitnessParts, one_mul]
  have inverseRotation : y * u - w * v = x := by
    change y * (x * y + z * w) - w * (z * y - x * w) = x
    calc
      _ = x * (y ^ 2 + w ^ 2) := by ring
      _ = x := by rw [unitWitnessParts, mul_one]
  have vBound : v ≤ Real.sqrt (1 - c ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    have h := pow_le_pow_left₀ cNonneg overlapBound 2
    linarith
  have energyNonneg : 0 ≤ energy := (sq_nonneg _).trans leakage
  have strictEnergy : energy < c ^ 2 := strict
  have yNonneg : 0 ≤ y := norm_nonneg _
  have wNonneg : 0 ≤ w := norm_nonneg _
  have yBound : Real.sqrt (1 - energy) ≤ y := by
    rw [← Real.sqrt_sq yNonneg]
    apply Real.sqrt_le_sqrt
    have hw : w ^ 2 ≤ energy := leakage
    linarith
  have wBound : w ≤ Real.sqrt energy := Real.le_sqrt_of_sq_le leakage
  have marginBound : margin ≤ x := by
    change Real.sqrt (c ^ 2 * (1 - energy)) -
      Real.sqrt (energy * (1 - c ^ 2)) ≤ x
    have complementNonneg : 0 ≤ 1 - energy :=
      sub_nonneg.mpr (strictEnergy.le.trans overlapLeOne)
    rw [mul_comm (c ^ 2) (1 - energy), Real.sqrt_mul complementNonneg (c ^ 2),
      Real.sqrt_sq cNonneg, Real.sqrt_mul energyNonneg, ← inverseRotation]
    exact sub_le_sub
      ((mul_le_mul_of_nonneg_right yBound cNonneg).trans
        (mul_le_mul_of_nonneg_left overlapBound yNonneg))
      ((mul_le_mul_of_nonneg_left vBound wNonneg).trans
        (mul_le_mul_of_nonneg_right wBound (Real.sqrt_nonneg _)))
  have positive : 0 < margin := fidelity_margin (c ^ 2) energy
    energyNonneg strictEnergy overlapLeOne
  exact ⟨positive, pow_le_pow_left₀ positive.le marginBound 2⟩
