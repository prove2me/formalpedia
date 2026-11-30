-- Prove2me | solution 1 for Nikodym.Scaffold.abs_mul_sub_prefixSum_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:52:25.976166+00:00
-- url     : https://prove2.me/submissions/d1528bba-e16a-463f-b778-1de61e38bb92

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Theorems.hex_87.hex_d8.Thm_Nikodym_Scaffold_rho_pos
import Theorems.hex_73.hex_a4.Thm_Nikodym_Scaffold_abs_sub_prefixSum_le
import Theorems.hex_fd.hex_bf.Thm_Nikodym_Params_D_mul_Q_sq_le_M
import Theorems.hex_45.hex_71.Thm_Nikodym_Scaffold_D_radix
import Theorems.hex_0b.hex_de.Thm_Nikodym_Scaffold_D_radix_mul_radix
import Theorems.hex_17.hex_80.Thm_Nikodym_Scaffold_box_mul_le
import Theorems.hex_54.hex_1a.Thm_Nikodym_Scaffold_mem_digitSpace
import Theorems.hex_88.hex_a6.Thm_Nikodym_Scaffold_radix_apply
attribute [local simp] Nikodym.Scaffold.radix_apply



set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) (hn1 : 1 ≤ n) (hq1 : 1 ≤ q)
    (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n)) {w w' : Fin k → R}
    (hw : w ∈ digitSpace S n q k ρ) (hw' : w' ∈ digitSpace S n q k ρ) (i : Fin k) (ε : ι) :
    |σ ε (w i * (prefixSum n q k w' i - prefixSum n q k w i))| ≤
      2 * ρ ^ 2 * (k + 1) * Params.M n q := by
  have hρ0 : 0 ≤ ρ := (rho_pos hn1 hρ).le
  have h1 : ∀ ε, |σ ε (w i)| ≤ ρ * Params.Q n q (i.val + 1) := fun ε ↦
    (mem_digitSpace S).mp hw i ε
  have h2 : ∀ ε, |σ ε (prefixSum n q k w' i - prefixSum n q k w i)| ≤
      2 * ρ * (i.val + 1) * Params.D n q (i.val + 2) := fun ε ↦
    abs_sub_prefixSum_le S hq1 hρ0 hw hw' i ε
  refine (box_mul_le h1 h2 ε).trans ?_
  have hDQ : (Params.D n q (i.val + 2) : ℝ) * Params.Q n q (i.val + 1) ≤ Params.M n q := by
    have h : Params.D n q (i.val + 2) * Params.Q n q (i.val + 1) ≤ Params.M n q := by
      have := Params.D_mul_Q_sq_le_M hn1 hq1 (i := i.val + 1) (by omega)
      rw [← D_radix_mul_radix (n := n) (q := q) (k := k) i, D_radix, radix_apply]
      calc Params.D n q (i.val + 1) * Params.Q n q (i.val + 1) * Params.Q n q (i.val + 1)
          = Params.D n q (i.val + 1) * Params.Q n q (i.val + 1) ^ 2 := by ring
        _ ≤ Params.M n q := this
    exact_mod_cast h
  have hi : (i.val : ℝ) + 1 ≤ k + 1 := by
    have := i.isLt
    exact_mod_cast (by omega : i.val + 1 ≤ k + 1)
  calc ρ * Params.Q n q (i.val + 1) * (2 * ρ * (i.val + 1) * Params.D n q (i.val + 2))
      = 2 * ρ ^ 2 * (i.val + 1) * (Params.D n q (i.val + 2) * Params.Q n q (i.val + 1)) := by
        ring
    _ ≤ 2 * ρ ^ 2 * (k + 1) * Params.M n q :=
        mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity)) hDQ (by positivity)
          (by positivity)
end Nikodym.Scaffold
