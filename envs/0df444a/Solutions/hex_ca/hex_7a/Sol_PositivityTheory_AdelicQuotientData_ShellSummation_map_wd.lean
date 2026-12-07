-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.ShellSummation.map_wd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:11:58.330937+00:00
-- url     : https://prove2.me/submissions/9e762ec9-5fd1-4600-bb46-71514d7ba333

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_ca.hex_1f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_VolumeShellOf
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.ShellSummation
set_option synthInstance.maxHeartbeats 400000
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
omit [IsTotallyComplex E]
namespace PositivityTheory.AdelicQuotientData.ShellSummation
theorem _root_.solution (μ : Measure (GA E k)) [μ.IsMulLeftInvariant] (β : GA E k → ℝ≥0∞) (z : GA E k) :
    Measure.map (fun g => z * g) (μ.withDensity β) = μ.withDensity (fun g => β (z⁻¹ * g)) := by
  ext s hs
  have key := lintegral_mul_left_eq_self (μ := μ) (s.indicator fun g => β (z⁻¹ * g)) z
  rw [Measure.map_apply (measurable_const_mul z) hs, withDensity_apply _ (measurable_const_mul z hs),
    withDensity_apply _ hs, ← lintegral_indicator (measurable_const_mul z hs), ← lintegral_indicator hs, ← key]
  refine lintegral_congr fun x => ?_
  by_cases hx : z * x ∈ s
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ (fun g => z * g) ⁻¹' s from hx),
      inv_mul_cancel_left]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ (fun g => z * g) ⁻¹' s from hx)]
end PositivityTheory.AdelicQuotientData.ShellSummation
