-- Prove2me | solution 1 for Formalism.MainNotions.BesselDiscreteSeries.fdegUniq_of_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:50:51.913527+00:00
-- url     : https://prove2.me/submissions/2ab25271-22a8-45a7-8b35-c7ee3cc86daf

import Definitions.hex_41.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TiesGen
import Definitions.hex_88.hex_53.Def_Formalism_LocalRingCardinality_SpanPowerMembership_SignSplitEquivInl
import Definitions.hex_97.hex_7c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_HaarDensityNeZero
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_de.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdCons
import Definitions.hex_03.hex_76.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaDensityUnique
import Definitions.hex_51.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdSubLtEqFactorial
import Definitions.hex_c2.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_PsiFor
import Definitions.hex_8a.hex_f8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_StdGapOfGapLap
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_be.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_FdegUniqG
import Theorems.hex_fb.hex_44.Thm_Formalism_MainNotions_BesselDiscreteSeries_dimVlam_pos_of_strictAnti
import Theorems.hex_00.hex_02.Thm_Formalism_MainNotions_BesselDiscreteSeries_muCD_eq_cdScale
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_96.hex_36.Thm_Formalism_MainNotions_S_Inh_obj_isHCParam_lamSH
import Theorems.hex_2a.hex_e5.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_fdegOf_of_isFdeg__7e1323883fb0
import Theorems.hex_2b.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_HW_kType_exists
import Theorems.hex_73.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_psiFor
import Theorems.hex_c2.hex_62.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_exists_isMu
import Theorems.hex_f3.hex_16.Thm_ReciprocityTheory_ChartRestriction_DS_UpperTriangularPsiTransport_key
import Theorems.hex_ea.hex_26.Thm_ReciprocityTheory_ChartRestriction_DS_fdCons_cd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselDiscreteSeries
open Formalism.BasicNotions.Examples₂ Formalism.MainNotions.S
namespace Formalism.MainNotions.BesselDiscreteSeries
theorem _root_.solution (R : Formalism.BasicNotions.Ranks) (P : Formalism.BasicNotions.HCParam R) (h : ℝ)
    (hp : 1 ≤ ReciprocityTheory.ChartRestriction.DS.pOf (epsSH R)) (hq : 1 ≤ ReciprocityTheory.ChartRestriction.DS.qOf (epsSH R))
    (hgap : Formalism.QuantumDeterminants.GapAtLeast (epsSH R) (lamSH R P) h)
    (hh : ReciprocityTheory.ChartRestriction.DS.thrStar (epsSH R) + 1 < h) :
    FdegUniq R P := by
  have hlam := Formalism.MainNotions.S.Inh.obj_isHCParam_lamSH R P
  refine ⟨ReciprocityTheory.ChartRestriction.DS.dimVlam (lamSH R P), dimVlam_pos_of_strictAnti hlam.1, ?_⟩
  intro V _ _ σ d hσ hd
  haveI : CompleteSpace V := hσ.1
  haveI : Nontrivial V := hσ.2.1
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  rw [← muCD_eq_cdScale] at hd
  have hq0 : 1 ≤ ReciprocityTheory.ChartRestriction.DS.S7.q0 (epsSH R) := le_min hp hq
  have h8 : 8 * ((2 * R.rS + R.k + 1 : ℕ) : ℝ) * ReciprocityTheory.ChartRestriction.DS.S7.q0 (epsSH R) < h := by
    have h1 := le_max_right
      (((2 * R.rS + R.k + 1 : ℕ) : ℝ) * (ReciprocityTheory.ChartRestriction.DS.pOf (epsSH R) : ℝ) *
        (ReciprocityTheory.ChartRestriction.DS.qOf (epsSH R) : ℝ) + 1)
      (16 * ((2 * R.rS + R.k + 1 : ℕ) : ℝ) * (ReciprocityTheory.ChartRestriction.DS.S7.q0 (epsSH R) : ℝ) +
        8 * Real.sqrt (2 * (ReciprocityTheory.ChartRestriction.DS.S7.q0 (epsSH R) : ℝ)))
    have h2 : 0 ≤ 8 * Real.sqrt (2 * (ReciprocityTheory.ChartRestriction.DS.S7.q0 (epsSH R) : ℝ)) := by positivity
    have h3 : 0 ≤ ((2 * R.rS + R.k + 1 : ℕ) : ℝ) * (ReciprocityTheory.ChartRestriction.DS.S7.q0 (epsSH R) : ℝ) := by positivity
    unfold ReciprocityTheory.ChartRestriction.DS.thrStar at hh
    linarith
  have hΨ : ∀ μ : Fin (2 * R.rS + R.k + 1) → ℝ, ReciprocityTheory.ChartRestriction.DS.S7.IsHCParam μ →
      ReciprocityTheory.ChartRestriction.DS.GapAtLeast (epsSH R) μ h →
      ∃ (T : ReciprocityTheory.ChartRestriction.DS.S7.KType (epsSH R) (ReciprocityTheory.ChartRestriction.DS.lowK (epsSH R) μ))
        (Ψ : Matrix (Fin (2 * R.rS + R.k + 1)) (Fin (2 * R.rS + R.k + 1)) ℂ → (T.V →L[ℂ] T.V)),
        ReciprocityTheory.ChartRestriction.DS.IsPsiFor (epsSH R) μ T Ψ := by
    intro μ hμ hgμ
    obtain ⟨T⟩ := ReciprocityTheory.ChartRestriction.DS.HW.kType_exists (epsSH R) μ hμ
    obtain ⟨m, hm⟩ := ReciprocityTheory.ChartRestriction.DS.Lap.LemK.exists_isMu hμ
    exact ⟨T, _, (ReciprocityTheory.ChartRestriction.DS.Lap.Base.psiFor _ _ μ h T m hμ hm hgμ hq0 h8).1⟩
  have key := ReciprocityTheory.ChartRestriction.DS.fdCons_cd hp hq hlam hgap hh hΨ hσ hv
  rw [ReciprocityTheory.ChartRestriction.DS.fdegOf_of_isFdeg' hd hv] at key
  exact key
end Formalism.MainNotions.BesselDiscreteSeries
