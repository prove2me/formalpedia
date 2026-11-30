-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.exists_nat_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:12:27.200883+00:00
-- url     : https://prove2.me/submissions/9f40f3b5-6065-43f0-a1a7-b36034c51454

import Definitions.hex_1c.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_MemIntegersOfMemIntAd
import Definitions.hex_99.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_LatticeVectorsBoundedBelow
import Mathlib.Tactic
import Theorems.hex_b9.hex_f4.Thm_Formalism_FourierDecayAlt_P_S6x5_exists_nat_mul_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
set_option maxHeartbeats 1000000

section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt

theorem aux_mul {K : Type} [Field K] [NumberField K] (e : K) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : K) * e ∈ (algebraMap (𝓞 K) K).range := by
  have halg : IsAlgebraic ℤ e := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic e)
  obtain ⟨d, hd, hi⟩ := halg.exists_integral_multiple
  refine ⟨d.natAbs, Int.natAbs_pos.mpr hd, ?_⟩
  have h : IsIntegral ℤ ((d.natAbs : K) * e) := by
    rcases Int.natAbs_eq d with h | h
    · have : (d.natAbs : K) * e = d • e := by
        rw [zsmul_eq_mul]; congr 1
        conv_rhs => rw [h]
        simp
      rw [this]; exact hi
    · have : (d.natAbs : K) * e = -(d • e) := by
        rw [zsmul_eq_mul, ← neg_mul]; congr 1
        conv_rhs => rw [h]
        simp
      rw [this]; exact hi.neg
  exact ⟨⟨_, h⟩, rfl⟩
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt
theorem _root_.solution {K : Type} [Field K] [NumberField K] (e : K) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : K) * e ∈ (algebraMap (𝓞 K) K).range  := by
  exact aux_mul e

