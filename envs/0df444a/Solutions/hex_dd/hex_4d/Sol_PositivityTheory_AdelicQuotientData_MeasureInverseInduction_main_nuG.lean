-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.MeasureInverseInduction.main_nuG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:53:19.710373+00:00
-- url     : https://prove2.me/submissions/b798d015-c1b4-48bc-8d1e-59396a2b5b09

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_45.hex_c8.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_MeasureInverseInduction
import Theorems.hex_12.hex_11.Thm_PositivityTheory_AdelicQuotientData_MeasureInverseInduction_blk_ratGL
import Theorems.hex_cf.hex_6d.Thm_PositivityTheory_AdelicQuotientData_MeasureInverseInduction_inv_nuG
import Theorems.hex_8e.hex_3b.Thm_PositivityTheory_AdelicQuotientData_MeasureInverseInduction_sf_nuG
import Theorems.hex_f9.hex_72.Thm_PositivityTheory_AdelicQuotientData_MeasureInverseInduction_ae_nuG
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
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
open PositivityTheory.AdelicQuotientData.MeasureInverseInduction
set_option synthInstance.maxHeartbeats 400000
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
variable [IsTotallyComplex E]
namespace PositivityTheory.AdelicQuotientData.MeasureInverseInduction
theorem _root_.solution (hD0 : D0) (hN1 : N1) (Γ : Set (GL (Fin k) E)) (d : ℕ) (hd : d ≤ k)
    (hinv : ∀ γ ∈ Γ, γ⁻¹ ∈ Γ) (hblk : ∀ γ ∈ Γ, GlobalTheory (k - d) γ) :
    SFinite (nuG Γ d) ∧ Measure.map (fun h => h⁻¹) (nuG Γ d) = nuG Γ d ∧
      ∀ᵐ h ∂nuG Γ d, ∃ γ u, γ ∈ Γ ∧ UU (k - d) u ∧ h = ratGL E k γ * u := by
  obtain ⟨hsf, hae, hinvν, -, hconj⟩ := hN1 E k d hd
  haveI := hsf
  refine ⟨sf_nuG Γ d, inv_nuG Γ d hinvν (fun γ hγ F hF => ?_) hinv, ae_nuG Γ d hae⟩
  rw [hconj _ (blk_ratGL (hblk γ hγ)) F hF, (hD0 E k).2.2.2.1 γ, inv_one, ENNReal.ofReal_one, one_pow, one_mul]
end PositivityTheory.AdelicQuotientData.MeasureInverseInduction
