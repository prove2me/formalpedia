-- Prove2me | solution 1 for LownerHeinzCore.operatorConcaveOn_ratio_add_t_Ici
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:43:03.854546+00:00
-- url     : https://prove2.me/submissions/379e88aa-c148-456e-86b3-dd3428447632

import Definitions.hex_a4.hex_84.Def_Quantum_TraceInequality_LownerHeinz_Reciprocal
import Definitions.hex_3f.hex_98.Def_Quantum_TraceInequality_LownerHeinz_RpowZeroOne
import Theorems.hex_b1.hex_c8.Thm_LownerHeinzCore_cfcR_ratio_add_le_cfcR_ratio_add_of_le
import Theorems.hex_ec.hex_32.Thm_LownerHeinzCore_isSelfAdjoint_convexCombo
import Theorems.hex_84.hex_fe.Thm_LownerHeinzCore_nonneg_of_spectrum_subset_Ici
import Theorems.hex_cd.hex_d0.Thm_LownerHeinzCore_operatorConvexOn_one_div_add_t_Ici

attribute [local gcongr] LownerHeinzCore.cfcR_ratio_add_le_cfcR_ratio_add_of_le

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
namespace LownerHeinzCore
theorem _root_.solution :
  ∀ t : ℝ, 0 < t →
    OperatorConcaveOn (𝓐 := 𝓐) (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x / (x + t)) := by
  intro t ht
  dsimp [OperatorConcaveOn, OperatorConvexOn]
  intro A B u hA hB hu0 hu1 As Bs
  let g : ℝ → ℝ := fun x ↦ 1 / (x + t)
  set C : 𝓐 := (1 - u) • A + u • B
  have hC : IsSelfAdjoint C := by simpa [C] using isSelfAdjoint_convexCombo u hA hB
  have hC0 : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg
      (smul_nonneg (sub_nonneg.mpr hu1) (nonneg_of_spectrum_subset_Ici hA As))
      (smul_nonneg hu0 (nonneg_of_spectrum_subset_Ici hB Bs))
  have Cs : spectrum ℝ C ⊆ Set.Ici (0 : ℝ) := by
    intro x hx
    exact spectrum_nonneg_of_nonneg (𝕜 := ℝ) (A := 𝓐) (a := C) hC0 hx
  have hcalc (T : 𝓐) (hT : IsSelfAdjoint T) (Ts : spectrum ℝ T ⊆ Set.Ici (0 : ℝ)) :
      cfcR (fun x : ℝ ↦ -(x / (x + t))) T =
        algebraMap ℝ 𝓐 (-1 : ℝ) + t • cfcR g T := by
    have hne : ∀ x ∈ spectrum ℝ T, x + t ≠ 0 := fun x hx ↦
      ne_of_gt (add_pos_of_nonneg_of_pos (Ts hx) ht)
    have hg : ContinuousOn g (spectrum ℝ T) := by
      simp only [g, one_div]
      exact (continuousOn_id.add continuousOn_const).inv₀ hne
    dsimp [cfcR]
    calc
      cfcR (fun x : ℝ ↦ -(x / (x + t))) T =
          cfcR (fun x : ℝ ↦ (-1 : ℝ) + t * g x) T := by
        apply cfc_congr
        intro x hx
        simp only [g]
        field_simp [hne x hx]
        ring
      _ = algebraMap ℝ 𝓐 (-1 : ℝ) + cfcR (fun x : ℝ ↦ t * g x) T := by
        simpa using cfc_const_add (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint)
          (r := (-1 : ℝ)) (f := fun x : ℝ ↦ t * g x) (a := T)
          (hf := continuousOn_const.mul hg) (ha := hT)
      _ = algebraMap ℝ 𝓐 (-1 : ℝ) + t • cfcR g T := by
        simp [cfc_const_mul (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint)
          (r := t) (f := g) (a := T) (hf := hg)]
  have hscale :
      t • cfcR g C ≤
        t • ((1 - u) • cfcR g A + u • cfcR g B) :=
    smul_le_smul_of_nonneg_left (by
      simpa [g, C] using
        (operatorConvexOn_one_div_add_t_Ici (𝓐 := 𝓐) t ht)
          (A := A) (B := B) (t := u) hA hB hu0 hu1 As Bs) ht.le
  rw [hcalc C hC Cs, hcalc A hA As, hcalc B hB Bs]
  calc
    algebraMap ℝ 𝓐 (-1 : ℝ) + t • cfcR g C ≤
        algebraMap ℝ 𝓐 (-1 : ℝ) +
          t • ((1 - u) • cfcR g A + u • cfcR g B) := add_le_add_right hscale _
    _ = (1 - u) • (algebraMap ℝ 𝓐 (-1 : ℝ) + t • cfcR g A) +
        u • (algebraMap ℝ 𝓐 (-1 : ℝ) + t • cfcR g B) := by module
end LownerHeinzCore
