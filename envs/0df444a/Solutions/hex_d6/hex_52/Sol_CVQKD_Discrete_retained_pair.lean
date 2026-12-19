-- Prove2me | solution 1 for CVQKD.Discrete.retained_pair
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:52:09.34461+00:00
-- url     : https://prove2.me/submissions/5e235681-9531-4cd4-9308-f45533e30a0e

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_ad.hex_fe.Def_CVQKD_Discrete_Protocol_Transfer
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_5c.hex_b6.Thm_CVQKD_Discrete_branch_roots

noncomputable section

section
/-! Split a coherent amplitude before dephasing or summing the flags. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
namespace CVQKD.Discrete

variable {n : ℕ}

open CVQKD.TraceClass CVQKD.Invariant
variable {m l k : ℕ} {H E J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Fintype J]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem weighted_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : H) :
    a * b * ‖x+y‖^2 ≤ (a+b) * (b*‖x‖^2 + a*‖y‖^2) := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2)
    (mul_pos ha hb).le).trans ?_
  nlinarith only [sq_nonneg (b*‖x‖ - a*‖y‖)]
end CVQKD.Discrete
end

/-! Split a coherent amplitude before dephasing or summing the flags. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD
open CVQKD.Discrete
variable {n : ℕ}
open CVQKD.TraceClass CVQKD.Invariant
variable {m l k : ℕ} {H E J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Fintype J]

theorem solution (A : ScoreTest n m l) (B : ScoreTest n m k)
    (hAB : ∀ r, A.accepted r ⊆ B.accepted r)
    (L : Levels m →L[ℂ] Levels m) (Φ : TC H →ₗ[ℂ] TC (Blocks J E))
    (hp : ∀ X, X.val.IsPositive → (Φ X).val.IsPositive)
    (ht : ∀ X, TraceClass.trace (Φ X) = TraceClass.trace X)
    (U : J → ModeUnitary n) (x y : Joint n H)
    (hxy : Integrable (retainedDensity A L Φ U (x+y)))
    (hx : Integrable (retainedDensity A L Φ U x)) (hy : Integrable (retainedDensity B L Φ U y))
    {a b X Y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx' : retainedMass A L Φ U x ≤ a*X) (hy' : retainedMass B L Φ U y ≤ b*Y) :
    retainedMass A L Φ U (x+y) ≤ (a+b)*(X+Y) := by
  obtain ⟨R,hr,_⟩ := branch_roots Φ hp ht
  have he (z : Outcome n) : a*b*retainedDensity A L Φ U (x+y) z ≤
      (a+b)*(b*retainedDensity A L Φ U x z + a*retainedDensity B L Φ U y z) := by
    simp only [retainedDensity,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro r _
    by_cases hz : z ∈ A.accepted r
    · simp only [Set.indicator_of_mem hz,Set.indicator_of_mem (hAB r hz),← hr,
        sampleVector,map_add]
      exact weighted_pair ha hb _ _
    · simp only [Set.indicator_of_notMem hz,mul_zero,zero_add]
      by_cases hw : z ∈ B.accepted r
      · rw [Set.indicator_of_mem hw,← hr]
        positivity
      · simp [Set.indicator_of_notMem hw]
  have hi := integral_mono (hxy.const_mul (a*b))
    (((hx.const_mul b).add (hy.const_mul a)).const_mul (a+b)) he
  rw [integral_const_mul, integral_const_mul, integral_add' (hx.const_mul b) (hy.const_mul a),
    integral_const_mul, integral_const_mul] at hi
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  have hz : a*b*retainedMass A L Φ U (x+y) ≤
      (a+b)*(b*retainedMass A L Φ U x + a*retainedMass B L Φ U y) := by
    unfold retainedMass
    have hmul := mul_le_mul_of_nonneg_left hi (show 0 ≤ (Real.pi⁻¹)^n by positivity)
    rw [mul_left_comm _ (a*b), mul_left_comm _ (a+b), mul_add,
      mul_left_comm _ b, mul_left_comm _ a] at hmul
    exact hmul
  exact hz.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hx' hb.le) (mul_le_mul_of_nonneg_left hy' ha.le))
    (add_pos ha hb).le).trans_eq (by ring))
