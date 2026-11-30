-- Prove2me | solution 1 for RootFieldNumerics.Ref.div_const_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:01:32.602132+00:00
-- url     : https://prove2.me/submissions/981c6a18-e0fb-405c-8c19-6d80a6270b91

import Mathlib
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_bf.hex_82.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UnitRatioDivisorSupportEq
import Definitions.hex_67.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartLatticeNormMembership
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_d5.hex_a8.Def_Development_WeilBound_CoreStatements_FlagImmersions_DivCycleEqZeroOfNotMemZ
import Theorems.hex_1b.hex_09.Thm_RootFieldNumerics_Ref_divCycle_applyZ
import Theorems.hex_5d.hex_47.Thm_RootFieldNumerics_Ref_mem_of_mem_divSuppZ
import Theorems.hex_db.hex_10.Thm_RootFieldNumerics_Ref_charOf_dvd
import Theorems.hex_5c.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_PB_prime_charOf_of_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Ref
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
set_option linter.unusedSectionVars false
open ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]
namespace RootFieldNumerics.Ref
theorem _root_.solution {P W : Ideal (MRing ι)} {m : ℕ} (hm : 0 < m)
    (h : ¬ ((charOf W).Prime ∧ charOf W ∣ m)) : divCycle P (C (m : ℤ)) W = 0 := by
  classical
  rw [divCycle_applyZ, if_neg]
  intro hW
  have hd := charOf_dvd (mem_of_mem_divSuppZ hW)
  refine h ⟨PB.prime_charOf_of_ne_zero hW.1.1.1 fun h0 => ?_, hd⟩
  rw [h0, zero_dvd_iff] at hd
  omega
end RootFieldNumerics.Ref
