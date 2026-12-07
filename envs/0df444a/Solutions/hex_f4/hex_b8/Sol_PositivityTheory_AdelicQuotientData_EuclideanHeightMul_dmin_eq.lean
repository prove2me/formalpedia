-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.EuclideanHeightMul.dmin_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:05:48.2105+00:00
-- url     : https://prove2.me/submissions/385660e5-6a40-4512-9ebe-9574f0bf2416

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_6a.hex_8d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_EuclideanHeightMul
import Theorems.hex_be.hex_56.Thm_PositivityTheory_AdelicQuotientData_EuclideanHeightMul_dmin_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e3.hex_0d.Thm_GroundTheory_Automorphic_Reduction_exists_height_min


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
open PositivityTheory.AdelicQuotientData.EuclideanHeightMul
open GroundTheory.Automorphic
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.EuclideanHeightMul
theorem _root_.solution (hDpos : ∀ g : GA E k, 0 < Dt g) (hpos : ∀ (g : GA E k) ξ, ξ ≠ 0 → 0 < ht g ξ)
    (hk : 1 ≤ k) (g : GA E k) : ∃ x : Fin k → E, x ≠ 0 ∧ dmin g = ht g x := by
  obtain ⟨x, hx, h⟩ := Reduction.exists_height_min (K := E) hk g
  have : Nonempty {ξ : Fin k → E // ξ ≠ 0} := ⟨⟨x, hx⟩⟩
  refine ⟨x, hx, le_antisymm (dmin_le hpos g hx) (le_ciInf fun ξ => ?_)⟩
  exact div_le_div_of_nonneg_right (h ξ.1 ξ.2) (Real.rpow_nonneg (hDpos g).le _)
end PositivityTheory.AdelicQuotientData.EuclideanHeightMul
