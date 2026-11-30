-- Prove2me | solution 1 for LiCriterion.taylorCoeff_finite_on_finiteZeros
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:14:42.942078+00:00
-- url     : https://prove2.me/submissions/4b2e6d1c-a124-4c5d-aaff-26c43043714f

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_85.hex_18.Thm_LiCriterion_NontrivialZero_ne_one
import Theorems.hex_9a.hex_4d.Thm_LiCriterion_NontrivialZero_ne_zero
import Theorems.hex_7d.hex_a2.Thm_LiCriterion_taylorCoeff_finite_Li
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (T : Finset NontrivialZero) (n : ℕ) :
    let S : Finset ℂ := T.image (fun ρ => ρ.val)
    let fS := fun s => ∏ c ∈ S, (1 - s/c)
    let φS := fun z => fS (1/(1-z))
    (deriv^[n] (logDeriv φS)) 0 / n.factorial
      = ∑ ρ ∈ S, (1 - (1 - 1/ρ) ^ (-(n+1 : ℤ))) := by
  classical
  intro S fS φS
  -- Show 0 ∉ S and 1 ∉ S to apply `taylorCoeff_finite_Li`.
  have hS0 : (0 : ℂ) ∉ S := by
    intro h
    rcases Finset.mem_image.mp h with ⟨ρ, hρT, hval⟩
    exact (NontrivialZero.ne_zero ρ) (by simp [hval])
  have hS1 : ∀ c ∈ S, c ≠ (1 : ℂ) := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨ρ, hρT, rfl⟩
    exact NontrivialZero.ne_one ρ
  -- Apply the finite formula
  have := taylorCoeff_finite_Li (S := S) hS0 n (by intro c hc; exact hS1 c hc)
  simpa [fS, φS]
end LiCriterion
