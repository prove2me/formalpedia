-- Prove2me | solution 1 for GlobalTheory.NormDl.dv_mean
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:57:46.41626+00:00
-- url     : https://prove2.me/submissions/58671a5c-e0a2-4e14-86d3-2f935e8cceb6

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOne
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination
import Definitions.hex_fd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowHeckeNorm
import Theorems.hex_ac.hex_77.Thm_GlobalTheory_NormDl_eOm_mul_nat
import Theorems.hex_56.hex_2c.Thm_GlobalTheory_NormDl_coeff_tr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue GlobalTheory.ThAdd
open scoped MatrixGroups
open GlobalTheory GlobalTheory.NormDl
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ)
namespace GlobalTheory.NormDl
theorem _root_.solution {A : ValuationSubring Ω} {n : ℕ} (l : ℕ) [NeZero l] {w : HahnSeries ℚ Ω} (hw : Dv A l n w)
    (h : subHom ε l 1 w = w) :
    Dv A l n (HahnSeries.C ((l : Ω)⁻¹) * ∑ j ∈ Finset.range l, subHom ε (j : ℕ) 1 w) := by
  haveI : CharZero Ω := ε.charZero
  have h0 : (l : Ω) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne l)
  intro r
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_sum]
  simp only [coeff_tr, eOm_mul_nat]
  rw [← Finset.sum_mul]
  by_cases h1 : eOm ε r = 1
  · obtain ⟨z, hz, e⟩ := hw r
    refine ⟨z, hz, ?_⟩
    rw [← e, h1]; simp [h0]
  · refine ⟨0, zero_mem A, ?_⟩
    by_cases h2 : w.coeff r = 0
    · simp [h2]
    have h3 : eOm ε r ^ l = 1 := by
      have := congrArg (fun x => x.coeff r) h
      simp only [coeff_tr, eOm_mul_nat] at this
      exact (mul_left_eq_self₀.1 this).resolve_right h2
    rw [geom_sum_eq h1, h3]; simp
end GlobalTheory.NormDl
