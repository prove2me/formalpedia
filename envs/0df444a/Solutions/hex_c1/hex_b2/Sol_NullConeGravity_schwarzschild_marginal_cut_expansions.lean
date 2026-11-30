-- Prove2me | solution 1 for NullConeGravity.schwarzschild_marginal_cut_expansions
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T07:10:42.299189+00:00
-- url     : https://prove2.me/submissions/3520e8ab-591c-4c05-be6f-d17c02c90e5a

import Definitions.hex_2c.hex_77.Def_Atlas_Schwarzschild_Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open ExactVacuumAtlas ExactVacuumAtlas.Schwarzschild
open scoped BigOperators

private theorem ingoing_pairing (M : ℝ) (x u w : Pt 4) :
    (∑ i, ∑ j, gEF M 1 i j x * u i * w j) =
      -(1 - 2 * M / x 1) * u 0 * w 0 + u 0 * w 1 + u 1 * w 0 +
        (x 1)^2 * u 2 * w 2 + ((x 1)^2 * Real.sin (x 2)^2) * u 3 * w 3 := by
  simp [Fin.sum_univ_four, gEF]

private theorem radial_metric_entry (M : ℝ) (i : Fin 4) (x : Pt 4) :
    gEF M 1 i 1 x = if i = 0 then 1 else 0 := by
  fin_cases i
  · rfl
  · change gEF M 1 (1 : Fin 4) 1 x = 0
    rfl
  · change gEF M 1 (2 : Fin 4) 1 x = 0
    rfl
  · change gEF M 1 (3 : Fin 4) 1 x = 0
    rfl

private theorem inward_christoffel (M : ℝ) (x : Pt 4) (i : Fin 4) :
    christoffel (gEF M 1) (giEF M 1) i 1 1 x = 0 := by
  have hrad (k : Fin 4) : pd 1 (gEF M 1 k 1) x = 0 := by
    simp [pd, radial_metric_entry]
  have hrr (k : Fin 4) : pd k (gEF M 1 1 1) x = 0 := by
    simp [pd, radial_metric_entry]
  simp [christoffel, hrad, hrr]

/-- The round Schwarzschild marginal cut in the regular ingoing chart.
The two area expansions and the squared radius gradient obey
Eqs. (5.51) and (5.52a) of Chandrasekaran v1. -/
theorem solution (M v θ φ : ℝ) (hM : 0 < M) (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    let f := fun r : ℝ => 1 - 2 * M / r
    let z := fun r : ℝ => ![v, r, θ, φ]
    let out := fun r : ℝ => ![1, f r / 2, 0, 0]
    let inward : Pt 4 := ![0, -1, 0, 0]
    let grad := fun r : ℝ => ![1, f r, 0, 0]
    let pair := fun (r : ℝ) (u w : Pt 4) =>
      ∑ i, ∑ j, gEF M 1 i j (z r) * u i * w j
    let expansion := fun (r : ℝ) (k : Pt 4) => 2 * k 1 / r
    (∀ r > 0,
      z r ∈ domEF ∧
      (pair r (out r) (out r) = 0 ∧ pair r inward inward = 0 ∧
        pair r (out r) inward = -1) ∧
      (∀ w : Pt 4, pair r (grad r) w = w 1) ∧
      (expansion r (out r) = f r / r ∧ expansion r inward = -2 / r) ∧
      (expansion r (out r) = 0 ↔ r = 2 * M) ∧
      (pair r (grad r) (grad r) = giEF M 1 1 1 (z r) ∧
        giEF M 1 1 1 (z r) =
          -(r^2 / 2) * (expansion r (out r) * expansion r inward)) ∧
      (∀ i : Fin 4, christoffel (gEF M 1) (giEF M 1) i 1 1 (z r) = 0)) ∧
    (z (2 * M) ∈ domEF ∧ expansion (2 * M) (out (2 * M)) = 0 ∧
      expansion (2 * M) inward < 0 ∧ giEF M 1 1 1 (z (2 * M)) = 0) := by
  intro f z out inward grad pair expansion
  have hdom (r : ℝ) (hr : 0 < r) : z r ∈ domEF := ⟨hr, hθ, hθπ⟩
  have hpair (r : ℝ) (u w : Pt 4) :
      pair r u w = -f r * u 0 * w 0 + u 0 * w 1 + u 1 * w 0 +
        r^2 * u 2 * w 2 + (r^2 * Real.sin θ ^ 2) * u 3 * w 3 :=
    ingoing_pairing M (z r) u w
  have hout (r : ℝ) : pair r (out r) (out r) = 0 := by
    rw [hpair]
    simp [out]
    ring
  have hin (r : ℝ) : pair r inward inward = 0 := by
    rw [hpair]
    simp [inward]
  have hcross (r : ℝ) : pair r (out r) inward = -1 := by
    rw [hpair]
    simp [out, inward]
  have hraise (r : ℝ) (w : Pt 4) : pair r (grad r) w = w 1 := by
    rw [hpair]
    simp [grad]
  have hExpOut (r : ℝ) : expansion r (out r) = f r / r := by
    change 2 * (f r / 2) / r = f r / r
    ring
  have hExpIn (r : ℝ) : expansion r inward = -2 / r := by
    change 2 * (-1 : ℝ) / r = -2 / r
    ring
  have hMarginal (r : ℝ) (hr : 0 < r) :
      expansion r (out r) = 0 ↔ r = 2 * M := by
    rw [hExpOut]
    change (1 - 2 * M / r) / r = 0 ↔ r = 2 * M
    constructor
    · intro h
      have hf := (div_eq_zero_iff.mp h).resolve_right hr.ne'
      field_simp [hr.ne'] at hf
      linarith
    · rintro rfl
      rw [div_self hr.ne', sub_self, zero_div]
  have hgi (r : ℝ) : giEF M 1 1 1 (z r) = f r := rfl
  have hId (r : ℝ) (hr : 0 < r) :
      giEF M 1 1 1 (z r) = -(r^2 / 2) * (expansion r (out r) * expansion r inward) := by
    rw [hgi, hExpOut, hExpIn]
    field_simp [hr.ne']
  refine ⟨?_, ?_⟩
  · intro r hr
    refine ⟨hdom r hr, ⟨hout r, hin r, hcross r⟩, hraise r,
      ⟨hExpOut r, hExpIn r⟩, hMarginal r hr, ⟨?_, hId r hr⟩, inward_christoffel M (z r)⟩
    rw [hraise, hgi]
    rfl
  · have hR : 0 < 2 * M := by positivity
    have hz : f (2 * M) = 0 := by
      change 1 - 2 * M / (2 * M) = 0
      rw [div_self hR.ne', sub_self]
    refine ⟨hdom _ hR, ?_, ?_, by rw [hgi, hz]⟩
    · rw [hExpOut, hz, zero_div]
    · rw [hExpIn]
      exact div_neg_of_neg_of_pos (by norm_num) hR

#print axioms solution
