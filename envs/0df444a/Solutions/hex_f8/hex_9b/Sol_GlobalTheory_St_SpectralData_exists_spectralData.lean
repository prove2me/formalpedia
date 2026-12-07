-- Prove2me | solution 1 for GlobalTheory.St.SpectralData.exists_spectralData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:48:10.945875+00:00
-- url     : https://prove2.me/submissions/3831ad61-cfd7-438f-b17a-1e9c174583ed

import Mathlib
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_dc.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InstExists
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_a5.hex_a9.Def_Formalism_PeriodIntegrals_BesselMapUniq
import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_06.hex_9c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_CoefWeightedLocHolds
import Definitions.hex_ca.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayClosed
import Definitions.hex_c9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_JExistsAll
import Definitions.hex_32.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatExistsOfForms0
import Definitions.hex_a2.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MExistsHolds
import Definitions.hex_de.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPlaceFunctionBlockExistsOfBesselCoef
import Definitions.hex_e0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenusMatchHolds
import Definitions.hex_ca.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HcExistsAll
import Definitions.hex_9f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LevelConjHolds
import Definitions.hex_db.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WittExistsHolds
import Definitions.hex_e6.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RescaleStep3
import Definitions.hex_7c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColDictCoreHolds
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FullExistsOfLocTied
import Definitions.hex_b5.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnLevelStabTriv
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinXOfDecay
import Definitions.hex_2b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGlobalSetting
import Theorems.hex_b0.hex_0a.Thm_GlobalTheory_St_SpectralData_exists_setting
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_3f.hex_ef.Thm_Formalism_L2_SG_Pf_wuDecayOfGap_of_jsz
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_45.hex_cf.Thm_GlobalTheory_FinitenessBundle_finX_of_decay
import Theorems.hex_bb.hex_80.Thm_GlobalTheory_St_colDictCore_holds
import Theorems.hex_37.hex_1d.Thm_GlobalTheory_columnLevel_stabTriv
import Theorems.hex_25.hex_ac.Thm_GlobalTheory_fullExists_of_locTied


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PackageTie2 Formalism.L2.SG.ColDict
open GlobalTheory GlobalTheory.St GlobalTheory.St.SpectralData
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.St.SpectralData
theorem _root_.solution : HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent → PI.BesselMapUniq.BesselMapUniq → Formalism.L2.SG.RowsDef.RowsFinDim → ∀ (D : D7) (F : ∀ u, Formalism.L2.Forms.Forms0 D u), Formalism.L2.SG.ConcreteSettingExists.GapHyp D → Formalism.L2.SG.Pf.LocCP.LocTied D → ∃ (X : HidaSetting D) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I) (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ) (Y : Formalism.L2.SG.Full.Full X) (hF : FinX Y) (tr : ∀ u, Transport X u (F u)), X.B.I = Formalism.L2.SG.InstExistsPf.instOf D ∧ (∀ x : X.B.I.E, HEq (X.ιE x) x) ∧ X.MeasTie hb ∧ Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsCharAF X.B.I.F ψ ∧ Formalism.L2.SG.LocVol.IsStdChar ψ ∧ Formalism.L2.SG.MassDataConc.MeasCompatψ X ψ ∧ (∀ w, Formalism.L2.SG.LocVol.LocCompatX X ψ w) ∧ Integrable X.ph (Formalism.L2.SG.ProjRows.muInf X.B.I) ∧ ∀ u, LevelMatch X (tr u) Y.hK ∧ ColDictInto X (tr u) Y.hK ∧ ColDictBij X (tr u) Y.hK ∧ ColDictIsom X (tr u) Y.hK (Y.cs u) (hF.shInj u) := by
  intro hSW hMU hRF D F hG hLT
  obtain ⟨X, hb, ψ, hI, hι, hM, hψ, hstd, hCm, hL, hT⟩ := exists_setting hSW D F hG
  obtain ⟨Y⟩ := GlobalTheory.fullExists_of_locTied D X hLT
  obtain ⟨hWD, hph⟩ := Formalism.L2.SG.Pf.wuDecayOfGap_of_jsz hMU D hG X
  have hF : FinX Y := GlobalTheory.FinitenessBundle.finX_of_decay hRF D X Y hWD hph
  choose tr htr using hT Y.hK
  refine ⟨X, hb, ψ, Y, hF, tr, hI, hι, hM, hψ, hstd, hCm, hL, hph, fun u => ?_⟩
  obtain ⟨-, h1, h2, h3⟩ := GlobalTheory.St.colDictCore_holds D X u (F u) (tr u) Y.hK (htr u)
    (GlobalTheory.columnLevel_stabTriv D X Y.hK u)
  exact ⟨htr u, h1, h2, h3 _ (Y.cs u) (hF.shInj u) (Y.colReps u)⟩
end GlobalTheory.St.SpectralData
