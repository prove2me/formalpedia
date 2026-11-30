-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Meas.mG_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:33:40.104799+00:00
-- url     : https://prove2.me/submissions/b2415fb5-3ab2-4a31-804f-510e691c988e

import Mathlib
import Definitions.hex_94.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MExistsCut
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_b8.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NumFieldHosCountable
import Definitions.hex_99.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MeasCore
import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MeasInfCut
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_35.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MultiplicityGExists
import Theorems.hex_aa.hex_ab.Thm_Formalism_L2_SG_Pf_Meas_haarV_isHaar
import Theorems.hex_85.hex_7c.Thm_Formalism_L2_SG_Pf_Meas_haarB_isHaar
import Theorems.hex_45.hex_bb.Thm_Formalism_L2_SG_Pf_Meas_muA_map_toHA
import Theorems.hex_72.hex_33.Thm_Formalism_FrobeniusOrbits_Discr_finrank_two
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology
open scoped TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology
open scoped TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology
open scoped TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology
open scoped TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology
open scoped TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Meas
open Formalism.L2.SG.Measures Formalism.L2.SG.AdBridge Formalism.L2.SG.MExistsCut Formalism.IndefR.Eqv.G5
variable (I : Formalism.MainNotions.S.AutInst) (hb : AdBridgeIso I)
variable (μf : Measure I.Gf) [μf.IsHaarMeasure] [SigmaFinite μf]
namespace Formalism.L2.SG.Pf.Meas
theorem _root_.solution (r : ℕ) : (mG I hb μf r).IsTextNorm := by
  obtain ⟨⟨g1, g2, g3, g4, g5⟩, ⟨h1, h2, h3, h4, h5⟩, ⟨k1, k2, k3, k4, k5⟩⟩ := grp_facts I.cm.sig I.J (finrank_two I)
  have hinf : ((Formalism.L2.SG.ProjRows.muInf I).map (toInfI I hb)).IsHaarMeasure := by
    show ((Formalism.L2.SG.ProjRows.muInf I).map (eInf I hb)).IsHaarMeasure
    have : (Formalism.L2.SG.ProjRows.muInf I).IsHaarMeasure := inferInstance
    have : BorelSpace I.Ginf := inferInstance
    have : IsTopologicalGroup I.Ginf := inferInstance
    exact ContinuousMulEquiv.isHaarMeasure_map _ (eInf I hb)
  have hfin : (μf.map (toFinI I hb)).IsHaarMeasure := by
    show (μf.map (eFin I hb)).IsHaarMeasure
    exact ContinuousMulEquiv.isHaarMeasure_map _ (eFin I hb)
  refine ⟨?_, hinf, hfin, fun v => haarV_isHaar I.cm.sig I.J (finrank_two I) v,
    fun X0 => haarB_isHaar I.cm.sig I.J (finrank_two I) X0, ?_⟩
  · show ((I.muA μf).map (toHA I hb)).IsHaarMeasure
    rw [muA_map_toHA]
    infer_instance
  · show ((I.muA μf).map (toHA I hb)).map (splitA I.cm.sig I.J) = _
    rw [muA_map_toHA, Measure.map_map (splitA_cont I.cm.sig I.J (Formalism.L2.SG.Pf.bas I)).measurable
      (map_continuous (sA I.cm.sig I.J (finrank_two I)).symm).measurable]
    have : (splitA I.cm.sig I.J ∘ (sA I.cm.sig I.J (finrank_two I)).symm) = id := by
      funext k
      show sA I.cm.sig I.J (finrank_two I) ((sA I.cm.sig I.J (finrank_two I)).symm k) = k
      exact ContinuousMulEquiv.apply_symm_apply _ k
    rw [this, Measure.map_id]
    rfl
end Formalism.L2.SG.Pf.Meas
