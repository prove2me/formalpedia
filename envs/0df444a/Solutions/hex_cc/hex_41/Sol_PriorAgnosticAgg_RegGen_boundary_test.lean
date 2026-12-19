-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_boundary_test
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:11:36.829795+00:00
-- url     : https://prove2.me/submissions/21628dbd-1899-4100-8c1d-65e65d0c04b6

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_70.hex_b1.Thm_PriorAgnosticAgg_RegGen_finite_structure_ge

universe u

namespace PriorAgnosticAgg

namespace Bdry

/-- weights of the boundary structure at `0`: cells (0,y),(y,0) with θ = 0 (mass `a` each) and
(y,y) with θ = 1 (mass `b`); signal `0` = report 0, signal `1` = report y. -/
def w0 (a b : ℝ) : Bool → Fin 2 → Fin 2 → ℝ := fun θ i j =>
  if θ then (if i = 1 ∧ j = 1 then b else 0) else (if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then a else 0)

/-- weights of the boundary structure at `1`: cells (1,z),(z,1) with θ = 1 (mass `a` each) and
(z,z) with θ = 0 (mass `b`). -/
def w1 (a b : ℝ) : Bool → Fin 2 → Fin 2 → ℝ := fun θ i j =>
  if θ then (if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then a else 0) else (if i = 1 ∧ j = 1 then b else 0)

end Bdry

/-- **Boundary test.** For every aggregator `f` and every `y ∈ [0,1]`, the structures in which one
expert may be certain of the state give
`((1-y)(f(0,y)² + f(y,0)²) + y(1-f(y,y))²)/(2-y) ≤ R`, and the mirror image at `1`, for both
`R = Reg_{0,1}(f)` and `R = R_Gen(f)`. -/
theorem RegGen_boundary_test_aux (f : ℝ → ℝ → ℝ) (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ((((1 - y) * (f 0 y ^ 2 + f y 0 ^ 2) + y * (1 - f y y) ^ 2) / (2 - y) : ℝ) : EReal)
        ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    ((((1 - y) * (f 0 y ^ 2 + f y 0 ^ 2) + y * (1 - f y y) ^ 2) / (2 - y) : ℝ) : EReal)
        ≤ RegGen.{u} f ∧
    ((((1 - y) * ((1 - f 1 (1 - y)) ^ 2 + (1 - f (1 - y) 1) ^ 2) + y * f (1 - y) (1 - y) ^ 2)
        / (2 - y) : ℝ) : EReal) ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    ((((1 - y) * ((1 - f 1 (1 - y)) ^ 2 + (1 - f (1 - y) 1) ^ 2) + y * f (1 - y) (1 - y) ^ 2)
        / (2 - y) : ℝ) : EReal) ≤ RegGen.{u} f := by
  have h2y : 0 < 2 - y := by linarith
  set a := (1 - y) / (2 - y) with ha
  set b := y / (2 - y) with hb
  have a0 : 0 ≤ a := div_nonneg (by linarith) h2y.le
  have b0 : 0 ≤ b := div_nonneg hy0 h2y.le
  have hab : 2 * a + b = 1 := by rw [ha, hb]; field_simp; ring
  have hapb : a + b = 1 / (2 - y) := by rw [ha, hb]; field_simp; ring
  have hy : b / (a + b) = y := by rw [hapb, hb]; field_simp
  have hy' : b / (b + a) = y := by rw [add_comm, hy]
  have hz : a / (a + b) = 1 - y := by rw [hapb, ha]; field_simp
  have hz' : a / (b + a) = 1 - y := by rw [add_comm, hz]
  have e0 : ((1 - y) * (f 0 y ^ 2 + f y 0 ^ 2) + y * (1 - f y y) ^ 2) / (2 - y)
      = a * (f 0 y ^ 2 + f y 0 ^ 2) + b * (1 - f y y) ^ 2 := by
    rw [ha, hb]; field_simp
  have e1 : ((1 - y) * ((1 - f 1 (1 - y)) ^ 2 + (1 - f (1 - y) 1) ^ 2) + y * f (1 - y) (1 - y) ^ 2)
        / (2 - y)
      = a * ((1 - f 1 (1 - y)) ^ 2 + (1 - f (1 - y) 1) ^ 2) + b * f (1 - y) (1 - y) ^ 2 := by
    rw [ha, hb]; field_simp
  -- structure at 0
  have hw0 : ∀ θ i j, 0 ≤ Bdry.w0 a b θ i j := by
    intro θ i j; unfold Bdry.w0; split_ifs <;> first | exact a0 | exact b0 | exact le_refl 0
  have hs0 : ∑ θ, ∑ i, ∑ j, Bdry.w0 a b θ i j = 1 := by
    simp only [Fintype.sum_bool, Fin.sum_univ_two, Bdry.w0]; norm_num; linarith
  have H0 := RegGen_finite_structure_ge.{u} f 2 2 (Bdry.w0 a b) hw0 hs0
  have r0 : (∑ i, ∑ j, (Bdry.w0 a b false i j + Bdry.w0 a b true i j) *
        (f ((∑ j', Bdry.w0 a b true i j') / ∑ j', (Bdry.w0 a b false i j' + Bdry.w0 a b true i j'))
           ((∑ i', Bdry.w0 a b true i' j) / ∑ i', (Bdry.w0 a b false i' j + Bdry.w0 a b true i' j))
          - Bdry.w0 a b true i j / (Bdry.w0 a b false i j + Bdry.w0 a b true i j)) ^ 2)
      = a * (f 0 y ^ 2 + f y 0 ^ 2) + b * (1 - f y y) ^ 2 := by
    simp only [Fin.sum_univ_two, Bdry.w0]
    norm_num
    simp only [hy, hy', hz, hz']
    rcases eq_or_lt_of_le b0 with hb' | hb'
    · rw [← hb']; simp; ring
    · rw [div_self hb'.ne']; ring
  rw [r0, ← e0] at H0
  -- structure at 1
  have hw1 : ∀ θ i j, 0 ≤ Bdry.w1 a b θ i j := by
    intro θ i j; unfold Bdry.w1; split_ifs <;> first | exact a0 | exact b0 | exact le_refl 0
  have hs1 : ∑ θ, ∑ i, ∑ j, Bdry.w1 a b θ i j = 1 := by
    simp only [Fintype.sum_bool, Fin.sum_univ_two, Bdry.w1]; norm_num; linarith
  have H1 := RegGen_finite_structure_ge.{u} f 2 2 (Bdry.w1 a b) hw1 hs1
  have r1 : (∑ i, ∑ j, (Bdry.w1 a b false i j + Bdry.w1 a b true i j) *
        (f ((∑ j', Bdry.w1 a b true i j') / ∑ j', (Bdry.w1 a b false i j' + Bdry.w1 a b true i j'))
           ((∑ i', Bdry.w1 a b true i' j) / ∑ i', (Bdry.w1 a b false i' j + Bdry.w1 a b true i' j))
          - Bdry.w1 a b true i j / (Bdry.w1 a b false i j + Bdry.w1 a b true i j)) ^ 2)
      = a * ((1 - f 1 (1 - y)) ^ 2 + (1 - f (1 - y) 1) ^ 2) + b * f (1 - y) (1 - y) ^ 2 := by
    simp only [Fin.sum_univ_two, Bdry.w1]
    norm_num
    simp only [hy, hy', hz, hz']
    rcases eq_or_lt_of_le a0 with ha' | ha'
    · rw [← ha']; simp
    · rw [div_self ha'.ne']; ring
  rw [r1, ← e1] at H1
  exact ⟨H0.1, H0.2, H1.1, H1.2⟩

/-- **The quadratic tube cannot be widened past `0.63`.** For `κ ≥ 63/100`, both
`A ± κ (x₁ - x₂)²` (with `A` the arithmetic mean) fail to be general-minimax. -/
theorem RegGen_quadratic_tube_sharp_aux (κ : ℝ) (hκ : 63 / 100 ≤ κ) :
    ((1 / 4 : ℝ) : EReal) < RegGen.{u} (fun x₁ x₂ => (x₁ + x₂) / 2 + κ * (x₁ - x₂) ^ 2) ∧
    ((1 / 4 : ℝ) : EReal) < RegGen.{u} (fun x₁ x₂ => (x₁ + x₂) / 2 - κ * (x₁ - x₂) ^ 2) := by
  constructor
  · have h := (RegGen_boundary_test_aux.{u} (fun x₁ x₂ => (x₁ + x₂) / 2 + κ * (x₁ - x₂) ^ 2) (3 / 4)
      (by norm_num) (by norm_num)).2.1
    refine lt_of_lt_of_le ?_ h
    rw [EReal.coe_lt_coe_iff]
    have hF : 0.729375 ≤ (0 + 3 / 4) / 2 + κ * (0 - 3 / 4) ^ 2 := by norm_num; linarith
    norm_num at hF ⊢
    nlinarith
  · have h := (RegGen_boundary_test_aux.{u} (fun x₁ x₂ => (x₁ + x₂) / 2 - κ * (x₁ - x₂) ^ 2) (3 / 4)
      (by norm_num) (by norm_num)).2.2.2
    refine lt_of_lt_of_le ?_ h
    rw [EReal.coe_lt_coe_iff]
    have hF : 0.729375 ≤ 1 - ((1 + (1 - 3 / 4)) / 2 - κ * (1 - (1 - 3 / 4)) ^ 2) := by norm_num; linarith
    norm_num at hF ⊢
    nlinarith

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (f : ℝ → ℝ → ℝ) (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ((((1 - y) * (f 0 y ^ 2 + f y 0 ^ 2) + y * (1 - f y y) ^ 2) / (2 - y) : ℝ) : EReal)
        ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    ((((1 - y) * (f 0 y ^ 2 + f y 0 ^ 2) + y * (1 - f y y) ^ 2) / (2 - y) : ℝ) : EReal)
        ≤ RegGen.{u} f ∧
    ((((1 - y) * ((1 - f 1 (1 - y)) ^ 2 + (1 - f (1 - y) 1) ^ 2) + y * f (1 - y) (1 - y) ^ 2)
        / (2 - y) : ℝ) : EReal) ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    ((((1 - y) * ((1 - f 1 (1 - y)) ^ 2 + (1 - f (1 - y) 1) ^ 2) + y * f (1 - y) (1 - y) ^ 2)
        / (2 - y) : ℝ) : EReal) ≤ RegGen.{u} f :=
  RegGen_boundary_test_aux.{u} f y hy0 hy1
