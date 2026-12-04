-- Prove2me | solution 1 for GlobalTheory.PositiveMeans.exists_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:29:28.043289+00:00
-- url     : https://prove2.me/submissions/9ad8deda-ea0e-4b17-8e3d-6385c04c4a51

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_47.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AreaBoundedOfDiscrEqOne
import Definitions.hex_dc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanLogPeriodConjugatesEqChowlaSelbergStatement
import Definitions.hex_97.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLatticeStatement
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaHalfPeriodValueIsIntegralStatement
import Definitions.hex_d2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarValueLeMeanSquareGenusOneStatement
import Definitions.hex_eb.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicDataStatement
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizesStatement
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatumStatement
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLattice
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTwoTorsionCMPointAllConjugates
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBoundMeansPosLogAreaNormalisedTheta
import Theorems.hex_36.hex_68.Thm_GlobalTheory_CMData_exists_periodPair
import Theorems.hex_0a.hex_ba.Thm_GlobalTheory_CurveAlgebraic_exists_periodPair
import Theorems.hex_13.hex_a9.Thm_GlobalTheory_OddTheta_exists_periodPair
import Theorems.hex_ac.hex_7a.Thm_GlobalTheory_QuadraticZeta_exists_periodPair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.PositiveMeans
namespace GlobalTheory.PositiveMeans
theorem _root_.solution (Λ : AddSubgroup ℂ)
    (hΛ : ∃ w₁ w₂ : ℂ, LinearIndependent ℝ ![w₁, w₂] ∧ Λ = AddSubgroup.closure {w₁, w₂}) (t : ℂ) :
    ∃ v : ℂ, 2 * v ∈ Λ ∧ v ∉ Λ ∧ v - t ∉ Λ := by
  obtain ⟨L, h⟩ := GlobalTheory.OddTheta.exists_periodPair Λ hΛ
  by_cases h1 : L.ω₁ / 2 - t ∈ Λ
  · refine ⟨L.ω₂ / 2, ?_, ?_, fun h2 => ?_⟩
    · rw [h, mul_div_cancel₀ _ two_ne_zero]; exact L.ω₂_mem_lattice
    · rw [h]; exact L.ω₂_div_two_notMem_lattice
    · have h3 := (h _).1 (Λ.sub_mem h1 h2)
      have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice (L := L) (α := 1 / 2) (β := -1 / 2)).mp
        (by convert h3 using 1; push_cast; ring)
      norm_num at this
  · refine ⟨L.ω₁ / 2, ?_, ?_, h1⟩
    · rw [h, mul_div_cancel₀ _ two_ne_zero]; exact L.ω₁_mem_lattice
    · rw [h]; exact L.ω₁_div_two_notMem_lattice
end GlobalTheory.PositiveMeans
