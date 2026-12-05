-- Prove2me | solution 1 for GlobalTheory.UnfoldSum.free_small
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:20:36.285856+00:00
-- url     : https://prove2.me/submissions/3c367b55-2864-4898-8097-3885b5edb0e4

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizerStatement
import Definitions.hex_e5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralPeriodicCompactSupportEqFiniteSumStatement
import Definitions.hex_e8.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingIntegralEqFiniteSumOverNumberField
import Theorems.hex_ae.hex_45.Thm_GlobalTheory_UnfoldSum_coords_apply
import Theorems.hex_24.hex_e2.Thm_GlobalTheory_UnfoldSum_free_wt
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_UnfoldSum_wt_ne_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.UnfoldSum
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] {c : ℕ}
theorem solution (ϖ : kˣ) (hv : valuation k (ϖ : k) < 1) {B : ℕ}
    (y : {rs : (U ⊕ Fin c) × (U' ⊕ Fin (c + 1)) // Free 1 rs} → k)
    (hy : ∀ i, valuation k (y i) ≤ valuation k ((ϖ : k) ^ B)) :
    MaxM ((typeFrame ϖ (Equiv.refl (U ⊕ Fin c))).coords (typeFrame ϖ (Equiv.refl (U' ⊕ Fin (c + 1)))) (freeMat y)) := by
  classical
  intro r s
  rw [coords_apply]
  by_cases h : Free 1 (r, s)
  · obtain ⟨m, -, hw⟩ := free_wt ϖ (r, s) h
    simp only [freeMat, Matrix.of_apply, dif_pos h]
    rw [hw]
    have e1 : (wt ϖ r)⁻¹ * y ⟨(r, s), h⟩ * (wt ϖ r * (ϖ : k) ^ m * ϖ) = y ⟨(r, s), h⟩ * (ϖ : k) ^ m * ϖ := by
      have := wt_ne_zero ϖ r
      field_simp
    rw [e1, map_mul, map_mul, map_pow]
    have h1 : valuation k (y ⟨(r, s), h⟩) ≤ 1 := (hy _).trans (by rw [map_pow]; exact pow_le_one' hv.le _)
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le' (mul_le_one' h1 (pow_le_one' hv.le _))) hv
  · simp only [freeMat, Matrix.of_apply, dif_neg h, mul_zero, zero_mul, map_zero]
    exact zero_lt_one
