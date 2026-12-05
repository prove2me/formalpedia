-- Prove2me | solution 1 for GlobalTheory.StabCosets.afVec_injective
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:19:07.292055+00:00
-- url     : https://prove2.me/submissions/5eed6ce6-a626-495e-9f44-4928c8bc2ab5

import Mathlib
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_6c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryMulVecEqOfFormEqStatement
import Definitions.hex_bd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeGaussianSumOfLengthEqTsumStabilizerCosets
import Theorems.hex_a9.hex_48.Thm_GlobalTheory_PointLattice_mem_range_of_incl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
open GlobalTheory GlobalTheory.StabCosets
open GlobalTheory.RatDiscrete IsDedekindDomain
variable (I : AutInst)
theorem solution {m : ℕ} : Function.Injective (afVec I (m := m)) := by
  have hhalf : (2 : I.E)⁻¹ ∉ (algebraMap (𝓞 I.E) I.E).range := by
    rintro ⟨z, hz⟩
    have hint : IsIntegral ℤ ((2 : I.E)⁻¹) := by
      rw [← hz]
      exact z.isIntegral_coe
    have h2 : (2 : I.E)⁻¹ = algebraMap ℚ I.E (2 : ℚ)⁻¹ := by simp
    rw [h2, isIntegral_algebraMap_iff (algebraMap ℚ I.E).injective] at hint
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    simp only [algebraMap_int_eq, eq_intCast] at hm
    have h3 : ((m * 2 : ℤ) : ℚ) = 1 := by
      push_cast
      rw [hm]
      norm_num
    have h4 : m * 2 = 1 := by exact_mod_cast h3
    omega
  intro x y hxy
  funext i
  have h : Formalism.UG.inclE (F := I.F) (Af I.F) (x i) = Formalism.UG.inclE (F := I.F) (Af I.F) (y i) :=
    congrFun hxy i
  by_contra hne
  apply hhalf
  apply GlobalTheory.PointLattice.mem_range_of_incl (F := I.F)
  have hd : x i - y i ≠ 0 := sub_ne_zero.2 hne
  have e : (x i - y i) * (2 * (x i - y i))⁻¹ = (2 : I.E)⁻¹ := by
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hd, mul_one]
  rw [← e, map_mul, map_sub, h, sub_self, zero_mul]
  exact Subring.zero_mem _
