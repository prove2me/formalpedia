-- Prove2me | solution 1 for NullConeGravity.infinite_clock_subspace_of_weyl_orbit
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T22:23:07.611181+00:00
-- url     : https://prove2.me/submissions/310e1a6e-0be7-4d2a-8ab6-9f6880b4e620

import Theorems.hex_23.hex_27.Thm_NullConeExactAxialAudit_no_nonempty_finite_weyl_pair
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open Function Set

theorem solution {H : Type*} [AddCommGroup H] [Module ℂ H]
    (admitted : Submodule ℂ H) (U V : Module.End ℂ H) (phase : ℂ)
    (U_injective : Injective U) (V_injective : Injective V)
    (aperiodic : ∀ n : ℕ, 0 < n → phase ^ n ≠ 1) (seed : H) (nonzero : seed ≠ 0)
    (orbit_admitted : ∀ m n : ℕ, (U ^ m) ((V ^ n) seed) ∈ admitted)
    (weyl_on_orbit : ∀ m n : ℕ,
      U (V ((U ^ m) ((V ^ n) seed))) = phase • V (U ((U ^ m) ((V ^ n) seed)))) :
    ¬ FiniteDimensional ℂ admitted := by
  classical
  intro hfinite
  letI := hfinite
  let orbit := fun (m n : ℕ) => (U ^ m) ((V ^ n) seed)
  let W := Submodule.span ℂ (range (fun p : ℕ × ℕ => orbit p.1 p.2))
  have orbit_mem (m n : ℕ) : orbit m n ∈ W :=
    Submodule.subset_span ⟨(m, n), rfl⟩
  have le_admitted : W ≤ admitted := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨m, n⟩, rfl⟩
    exact orbit_admitted m n
  letI : FiniteDimensional ℂ W :=
    FiniteDimensional.of_injective (Submodule.inclusion le_admitted)
      (Submodule.inclusion_injective le_admitted)
  have seed_mem : seed ∈ W := by
    simpa [orbit] using orbit_mem 0 0
  let seedW : W := ⟨seed, seed_mem⟩
  have seedW_ne : seedW ≠ 0 := by
    intro h
    exact nonzero (congrArg Subtype.val h)
  letI : Nontrivial W := ⟨⟨seedW, 0, seedW_ne⟩⟩
  have phase_ne : phase ≠ 0 := by
    intro h
    have hzero : U (V seed) = 0 := by simpa [h] using weyl_on_orbit 0 0
    exact nonzero (V_injective (U_injective (by simpa using hzero)))
  have left_step (m n : ℕ) : U (orbit m n) = orbit (m + 1) n := by
    simp [orbit, pow_succ', Module.End.mul_apply]
  have right_step (m n : ℕ) : V (orbit m n) = (phase⁻¹) ^ m • orbit m (n + 1) := by
    induction m with
    | zero => simp [orbit, pow_succ', Module.End.mul_apply]
    | succ m ih =>
        calc
          _ = phase⁻¹ • U (V (orbit m n)) := by
            rw [← left_step m n, weyl_on_orbit m n, smul_smul, inv_mul_cancel₀ phase_ne, one_smul]
          _ = _ := by rw [ih, map_smul, left_step, smul_smul, pow_succ']
  have preserve (T : Module.End ℂ H) (hT : ∀ m n, T (orbit m n) ∈ W) :
      ∀ x ∈ W, T x ∈ W := by
    have hle : W ≤ Submodule.comap T W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨m, n⟩, rfl⟩
      exact hT m n
    exact fun _ hx => hle hx
  let A : Module.End ℂ W := U.restrict (preserve U (fun m n => by
    rw [left_step m n]
    exact orbit_mem (m + 1) n))
  let B : Module.End ℂ W := V.restrict (preserve V (fun m n => by
    rw [right_step m n]
    exact W.smul_mem _ (orbit_mem m (n + 1))))
  have inject_A : Injective A := by
    intro x y h
    exact Subtype.ext (U_injective (congrArg Subtype.val h))
  have inject_B : Injective B := by
    intro x y h
    exact Subtype.ext (V_injective (congrArg Subtype.val h))
  have in_ker : W ≤ LinearMap.ker (U * V - phase • (V * U)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨m, n⟩, rfl⟩
    apply LinearMap.mem_ker.mpr
    change U (V (orbit m n)) - phase • V (U (orbit m n)) = 0
    rw [weyl_on_orbit m n, sub_self]
  have relation : A * B = phase • (B * A) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (in_ker x.property))
  let b := Module.finBasis ℂ W
  let mat := LinearMap.toMatrixAlgEquiv b
  have det_ne (T : Module.End ℂ W) (hinj : Injective T) : (mat T).det ≠ 0 := by
    change (LinearMap.toMatrix b b T).det ≠ 0
    rw [LinearMap.det_toMatrix]
    intro hz
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz) (LinearMap.ker_eq_bot.mpr hinj)
  have mat_relation : mat A * mat B = phase • (mat B * mat A) := by
    simpa only [map_mul, map_smul] using congrArg mat relation
  exact NullConeExactAxialAudit.no_nonempty_finite_weyl_pair
    Module.finrank_pos aperiodic (det_ne A inject_A) (det_ne B inject_B) mat_relation
