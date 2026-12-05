-- Prove2me | solution 1 for Formalism.L2.KerInert.ISd.good_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:47:56.566682+00:00
-- url     : https://prove2.me/submissions/2ccf248f-a187-43bf-900b-8f6f83cd6b55

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Theorems.hex_d7.hex_2c.Thm_Formalism_L2_KerInert_ISd_lamC_of_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_dc.hex_94.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_norm_nat_coprime
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.ISd
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace Formalism.L2.KerInert.ISd
theorem _root_.solution (c : ℂ) (k n : ℕ) (hk : 0 < k) (hn : Nat.Coprime n p) (h : c ^ k * (n : ℂ) = 1) :
    Good lam c := by
  have hn0 : (n : ℂ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h; exact zero_ne_one h
  have hck : c ^ k = algebraMap ℚ ℂ ((n : ℚ)⁻¹) := by
    rw [map_inv₀, map_natCast]
    exact eq_inv_of_mul_eq_one_left h
  have hmem : c ∈ Qbar := by
    rw [mem_algebraicClosure_iff']
    refine IsIntegral.of_pow hk ?_
    rw [hck]
    exact isIntegral_algebraMap
  refine ⟨hmem, ?_⟩
  set y : Qbar := ⟨c, hmem⟩ with hy
  have hyk : y ^ k * (n : Qbar) = 1 := by
    apply Subtype.val_injective
    change Qbar.val (y ^ k * (n : Qbar)) = Qbar.val 1
    rw [map_mul, map_pow, map_natCast, map_one]
    exact h
  have hl := congrArg lam hyk
  rw [map_mul, map_pow, map_natCast, map_one] at hl
  have hnorm := congrArg norm hl
  rw [norm_mul, norm_pow, RestC.norm_nat_coprime p hn, mul_one, norm_one] at hnorm
  have h1 : ‖lam y‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp hnorm
  unfold IsIntP
  rw [lamC_of_mem lam hmem]
  exact le_of_eq h1
end Formalism.L2.KerInert.ISd
