-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.SeparatedThetaSum.real_ineq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:11:56.717802+00:00
-- url     : https://prove2.me/submissions/c8586280-2dec-4c70-84a6-3580539900f3

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_1e.hex_fc.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_SepSum
import Definitions.hex_a1.hex_25.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_SeparatedThetaSum
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open PositivityTheory.AdelicQuotientData.SeparatedThetaSum
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.SeparatedThetaSum
theorem _root_.solution (ρ : ℝ) (hρ : 0 < ρ) (d k a : ℕ) (hka : k ≤ a) :
    ((ρ ^ d) ^ k)⁻¹ * ((1 + ρ) ^ (d * a))⁻¹ ≤ ((ρ ^ d) ^ a)⁻¹ := by
  have ht : 0 < ρ ^ d := pow_pos hρ d
  have h1 : 1 ≤ (1 + ρ) ^ (d * a) := one_le_pow₀ (by linarith)
  have h2 : (ρ ^ d) ^ a ≤ (1 + ρ) ^ (d * a) := by
    rw [pow_mul]; exact pow_le_pow_left₀ ht.le (pow_le_pow_left₀ hρ.le (by linarith) d) a
  rcases le_total (ρ ^ d) 1 with h | h
  · have h3 : ((ρ ^ d) ^ k)⁻¹ ≤ ((ρ ^ d) ^ a)⁻¹ :=
      inv_anti₀ (pow_pos ht a) (pow_le_pow_of_le_one ht.le h hka)
    have h4 : ((1 + ρ) ^ (d * a))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    calc ((ρ ^ d) ^ k)⁻¹ * ((1 + ρ) ^ (d * a))⁻¹ ≤ ((ρ ^ d) ^ a)⁻¹ * 1 :=
          mul_le_mul h3 h4 (by positivity) (by positivity)
      _ = _ := mul_one _
  · have h3 : ((ρ ^ d) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h)
    have h4 : ((1 + ρ) ^ (d * a))⁻¹ ≤ ((ρ ^ d) ^ a)⁻¹ := inv_anti₀ (pow_pos ht a) h2
    calc ((ρ ^ d) ^ k)⁻¹ * ((1 + ρ) ^ (d * a))⁻¹ ≤ 1 * ((ρ ^ d) ^ a)⁻¹ :=
          mul_le_mul h3 h4 (by positivity) zero_le_one
      _ = _ := one_mul _
end PositivityTheory.AdelicQuotientData.SeparatedThetaSum
