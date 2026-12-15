-- Prove2me | solution 1 for OracleDistill.lemma_44
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:28:15.274004+00:00
-- url     : https://prove2.me/submissions/c8b0c58a-c114-4102-a718-296dbdb433d6

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill in
theorem OD44_depol_apply (p : ℝ) (ρ : Matrix Bool Bool ℂ) :
    depol p ρ = ((1 - 4 * p / 3 : ℝ) : ℂ) • ρ + ((2 * p / 3 : ℝ) : ℂ) • (ρ.trace • (1 : Matrix Bool Bool ℂ)) := by
  ext i j
  cases i <;> cases j <;>
    simp [depol, conjChan, pX, pY, pZ, Matrix.mul_apply, Matrix.trace] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

open OracleDistill in
theorem OD44_proj_ket (b : Bool) : proj (ket b) = Matrix.single b b (1 : ℂ) := by
  ext i j; cases b <;> cases i <;> cases j <;> simp [proj, ket]

theorem OD44_sum_single : ∑ b : Bool, Matrix.single b b (1 : ℂ) = 1 := by
  ext i j; cases i <;> cases j <;> simp

open OracleDistill in
theorem OD44_Q (V : Matrix Bool Bool ℂ) (hV : V ∈ Matrix.unitaryGroup Bool ℂ) (b : Bool) :
    (V * proj (ket b) * Vᴴ)ᴴ = V * proj (ket b) * Vᴴ ∧
    (V * proj (ket b) * Vᴴ) * (V * proj (ket b) * Vᴴ) = V * proj (ket b) * Vᴴ := by
  have h1 : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  rw [OD44_proj_ket]
  refine ⟨by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc], ?_⟩
  calc V * single b b 1 * Vᴴ * (V * single b b 1 * Vᴴ)
      = V * (single b b 1 * (Vᴴ * V) * single b b 1) * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = V * single b b 1 * Vᴴ := by rw [h1, Matrix.mul_one, Matrix.single_mul_single_same, mul_one]

open OracleDistill in
theorem OD44_sumQ (V : Matrix Bool Bool ℂ) (hV : V ∈ Matrix.unitaryGroup Bool ℂ) :
    ∑ b : Bool, V * proj (ket b) * Vᴴ = 1 := by
  have h2 : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  simp only [OD44_proj_ket]
  rw [← Finset.sum_mul, ← Finset.mul_sum, OD44_sum_single, Matrix.mul_one, h2]

open OracleDistill in
theorem OD44_K1 (V : Matrix Bool Bool ℂ) (hV : V ∈ Matrix.unitaryGroup Bool ℂ) :
    krausMap (fun i : Bool => V * proj (ket i) * Vᴴ) 1 = 1 := by
  change ∑ i : Bool, (V * proj (ket i) * Vᴴ) * 1 * (V * proj (ket i) * Vᴴ)ᴴ = 1
  simp only [Matrix.mul_one, (OD44_Q V hV _).1, (OD44_Q V hV _).2]
  exact OD44_sumQ V hV

open OracleDistill in
theorem OD44_Ktr (V : Matrix Bool Bool ℂ) (hV : V ∈ Matrix.unitaryGroup Bool ℂ) (ρ : Matrix Bool Bool ℂ) :
    (krausMap (fun i : Bool => V * proj (ket i) * Vᴴ) ρ).trace = ρ.trace := by
  change (∑ i : Bool, (V * proj (ket i) * Vᴴ) * ρ * (V * proj (ket i) * Vᴴ)ᴴ).trace = _
  rw [Matrix.trace_sum]
  simp only [Matrix.trace_mul_cycle _ ρ, (OD44_Q V hV _).1, (OD44_Q V hV _).2]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, OD44_sumQ V hV, Matrix.one_mul]

theorem solution (p : ℝ) :
    (∀ U ∈ Matrix.unitaryGroup Bool ℂ, ∀ ρ : Matrix Bool Bool ℂ,
      OracleDistill.depol p (U * ρ * Uᴴ) = U * OracleDistill.depol p ρ * Uᴴ) ∧
    (∀ V ∈ Matrix.unitaryGroup Bool ℂ,
      OracleDistill.krausMap (fun i : Bool => V * OracleDistill.proj (OracleDistill.ket i) * Vᴴ) ∘ₗ OracleDistill.depol p =
        OracleDistill.depol p ∘ₗ OracleDistill.krausMap (fun i : Bool => V * OracleDistill.proj (OracleDistill.ket i) * Vᴴ)) := by
  refine ⟨fun U hU ρ => ?_, fun V hV => ?_⟩
  · have h1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have h2 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    have htr : (U * ρ * Uᴴ).trace = ρ.trace := by
      rw [Matrix.trace_mul_cycle, h1, Matrix.one_mul]
    rw [OD44_depol_apply, OD44_depol_apply, htr]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h2]
  · refine LinearMap.ext fun ρ => ?_
    simp only [LinearMap.comp_apply]
    rw [OD44_depol_apply, OD44_depol_apply, map_add, map_smul, map_smul, map_smul, OD44_K1 V hV,
      OD44_Ktr V hV]
