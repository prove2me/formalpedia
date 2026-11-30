-- Prove2me | solution 1 for Nikodym.Scaffold.abs_prefixSumBelow_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:42:54.69226+00:00
-- url     : https://prove2.me/submissions/13bf9874-08f8-40a0-ad3c-b89acd7ec827

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Theorems.hex_56.hex_ac.Thm_Nikodym_Params_D_mono
import Theorems.hex_72.hex_8f.Thm_Nikodym_Scaffold_abs_term_le


set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) (hq : 1 ≤ q) (hρ : 0 ≤ ρ)
    {w : Fin k → R} (hw : w ∈ digitSpace S n q k ρ) (i : Fin k) (ε : ι) :
    |σ ε (prefixSumBelow n q k w i)| ≤ ρ * i.val * Params.D n q (i.val + 1) := by
  unfold prefixSumBelow
  rw [map_sum]
  calc |∑ j ∈ Finset.Iio i, σ ε ((D (radix n q k) j : R) * w j)|
      ≤ ∑ j ∈ Finset.Iio i, |σ ε ((D (radix n q k) j : R) * w j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ (Finset.Iio i).card • (ρ * Params.D n q (i.val + 1)) := by
        refine Finset.sum_le_card_nsmul _ _ _ fun j hj ↦ ?_
        refine (abs_term_le S hw j ε).trans ?_
        have hji : j < i := Finset.mem_Iio.mp hj
        have hji' : j.val < i.val := hji
        have hD := Params.D_mono (n := n) (q := q) hq (j := j.val + 2) (i := i.val + 1)
          (by omega) (by omega)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hD) hρ
    _ = ρ * i.val * Params.D n q (i.val + 1) := by
        rw [Fin.card_Iio, nsmul_eq_mul]
        ring
end Nikodym.Scaffold
