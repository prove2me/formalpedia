-- Prove2me | solution 1 for GlobalTheory.Shares.Model.deep_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:46:36.25273+00:00
-- url     : https://prove2.me/submissions/06349ec3-ffe8-4ddb-a4cb-88dc7a0e6460

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_7f.hex_4f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotJInjRdOfConst
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_3f.hex_44.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_SumPnormMonAll
import Definitions.hex_7c.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ArchAtEmptyOfRhoZero
import Theorems.hex_5a.hex_38.Thm_GlobalTheory_Shares_Model_mon_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.RunIn
open MvPolynomial
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} (R : Rdg X)
  (φ : MvPolynomial (Fin (WeightFamilies.dimY D j + 1)) ℂ →ₐ[ℂ] (R.Y → ℂ))
  (hsp : ∀ u : WeightFamilies.Wt D j, R.sp u Set.univ = (homogeneousSubmodule _ ℂ (u.n / 2)).map φ.toLinearMap)
  {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL) (t : Idx D j N → ℂ)
  (hs : ∀ i, R.s w t i = φ (MvPolynomial.X i))
include hs hsp
theorem solution (u : WeightFamilies.Wt D j) (a : ℕ) : R.deep w t u a ≤ (supp fun β => a ≤ tl β).map φ.toLinearMap := by
  refine Submodule.span_le.2 ?_
  rintro g ⟨α, f, hα, hf, rfl⟩
  rw [hsp] at hf
  obtain ⟨q, -, rfl⟩ := hf
  have := mon_eq R φ w t hs α 0
  rw [pow_zero, mul_one] at this
  refine ⟨monomial (ex 0 α) 1 * q, fun β hβ => ?_, by simp [this]⟩
  rw [coeff_monomial_mul', if_neg]
  intro hle
  apply hβ
  rw [← hα]
  exact Finset.sum_le_sum fun i _ => by simpa using hle i.succ
