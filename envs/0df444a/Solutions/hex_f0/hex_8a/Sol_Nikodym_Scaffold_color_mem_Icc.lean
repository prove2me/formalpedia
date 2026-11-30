-- Prove2me | solution 1 for Nikodym.Scaffold.color_mem_Icc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:27:57.20474+00:00
-- url     : https://prove2.me/submissions/824361d0-2908-49ed-ae9b-163671a2cbcc

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Theorems.hex_9a.hex_97.Thm_Nikodym_Scaffold_abs_prefixSum_le
import Theorems.hex_50.hex_9c.Thm_Nikodym_Scaffold_trace_sq_le
import Theorems.hex_60.hex_e8.Thm_Nikodym_Scaffold_color_eq
import Theorems.hex_29.hex_ec.Thm_Nikodym_Scaffold_trace_sq_nonneg


set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}
variable (n q k)
variable {n q k}
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) (hq : 1 ≤ q) (hρ : 0 ≤ ρ)
    (hρ2 : Fintype.card ι * ρ ^ 2 * (k + 1) ^ 2 ≤ 1) {w : Fin k → R}
    (hw : w ∈ digitSpace S n q k ρ) (i : Fin k) :
    color σ n q k w i ∈ Finset.Icc 0 ((Params.D n q (i.val + 2) : ℤ) ^ 2) := by
  rw [Finset.mem_Icc]
  have hc := color_eq n q k S w i
  have h0 := trace_sq_nonneg σ (prefixSum n q k w i)
  have hT := trace_sq_le fun ε ↦ abs_prefixSum_le S hq hρ hw i ε
  have hi : (i.val + 1 : ℝ) ≤ k + 1 := by
    have := i.isLt
    exact_mod_cast (by omega : i.val + 1 ≤ k + 1)
  have hsq : (i.val + 1 : ℝ) ^ 2 ≤ (k + 1) ^ 2 := pow_le_pow_left₀ (by positivity) hi 2
  have hbound : trace σ (prefixSum n q k w i ^ 2) ≤ (Params.D n q (i.val + 2) : ℝ) ^ 2 := by
    calc trace σ (prefixSum n q k w i ^ 2)
        ≤ Fintype.card ι * (ρ * (i.val + 1) * Params.D n q (i.val + 2)) ^ 2 := hT
      _ = (Fintype.card ι * ρ ^ 2 * (i.val + 1) ^ 2) * (Params.D n q (i.val + 2) : ℝ) ^ 2 := by
          ring
      _ ≤ 1 * (Params.D n q (i.val + 2) : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          calc (Fintype.card ι : ℝ) * ρ ^ 2 * (i.val + 1) ^ 2
              ≤ Fintype.card ι * ρ ^ 2 * (k + 1) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ ≤ 1 := hρ2
      _ = (Params.D n q (i.val + 2) : ℝ) ^ 2 := one_mul _
  constructor
  · have : (0 : ℝ) ≤ (color σ n q k w i : ℝ) := hc ▸ h0
    exact_mod_cast this
  · have : ((color σ n q k w i : ℤ) : ℝ) ≤ (((Params.D n q (i.val + 2) : ℤ) ^ 2 : ℤ) : ℝ) := by
      rw [hc]
      push_cast
      exact hbound
    exact_mod_cast this
end Nikodym.Scaffold
