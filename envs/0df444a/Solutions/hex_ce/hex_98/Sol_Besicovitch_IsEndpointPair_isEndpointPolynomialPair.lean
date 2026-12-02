-- Prove2me | solution 1 for Besicovitch.IsEndpointPair.isEndpointPolynomialPair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:03:33.824286+00:00
-- url     : https://prove2.me/submissions/6c95bf89-da0f-448d-b8d7-2bf086992b5b

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Theorems.hex_05.hex_05.Thm_Besicovitch_IsEndpointPair_radicands_pos
public import Theorems.hex_5c.hex_5a.Thm_Besicovitch_IsEndpointPair_endpointBalanceResidual_eq_zero
public import Theorems.hex_6e.hex_42.Thm_Besicovitch_IsEndpointPair_endpointGramResidual_eq_zero

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
namespace IsEndpointPair
theorem _root_.solution {c B : ℝ} (h : IsEndpointPair c B) :
    IsEndpointPolynomialPair c B := by
  let D := 4 * c ^ 2 - 2 * c - B
  let b := (2 * B - 3 * c ^ 2 + 2 * c - 1) / (c + 1)
  let A2 := (B ^ 2 - 1) / 2
  let C2 := (B ^ 2 + D ^ 2) / 2 - c ^ 2
  let A := Real.sqrt A2
  let C := Real.sqrt C2
  let R := 3 * c * b + c ^ 2 - 1
  have h_data := h
  simp only [IsEndpointPair] at h_data
  rcases h_data with ⟨hc_lo, hc_hi, hB_lo, hB_hi, hbalance, hgram, hx, hz, hk⟩
  have hA2 : 0 < A2 := by
    simpa [A2] using h.radicands_pos.1
  have hC2 : 0 < C2 := by
    simpa [C2, D] using h.radicands_pos.2
  have hA_sq : A ^ 2 = A2 := by
    simpa [A] using Real.sq_sqrt hA2.le
  have hC_sq : C ^ 2 = C2 := by
    simpa [C] using Real.sq_sqrt hC2.le
  have hA : 0 < A := by
    simpa [A] using Real.sqrt_pos.2 hA2
  have hC : 0 < C := by
    simpa [C] using Real.sqrt_pos.2 hC2
  have hR_eq : A + C = R := by
    simpa only [D, b, A2, C2, A, C, R] using hbalance
  have hR : 0 < R := by
    linarith
  have hQ : 0 < R ^ 2 - A2 - C2 := by
    rw [← hA_sq, ← hC_sq, ← hR_eq]
    nlinarith [mul_pos hA hC]
  dsimp only [IsEndpointPolynomialPair]
  exact ⟨hc_lo, hc_hi, hB_lo, hB_hi, hA2, hC2, hR, hQ,
    h.endpointBalanceResidual_eq_zero, h.endpointGramResidual_eq_zero, hx, hz, hk⟩
end IsEndpointPair
end Besicovitch
