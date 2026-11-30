-- Prove2me | solution 1 for P2M_massDataColumns_of__cbff14890d89
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:09:41.482368+00:00
-- url     : https://prove2.me/submissions/f0ff1584-7919-4130-8614-2389dfb07af0

import Definitions.hex_0c.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ColsDimStepOf
import Definitions.hex_4c.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_UnitaryLevelClosureSubgroup
import Definitions.hex_e8.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxGroup
import Definitions.hex_c1.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxTop
import Definitions.hex_2f.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_OpenCompact
import Mathlib
import Definitions.hex_7d.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ClassCount
import Definitions.hex_f4.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_Transfer
import Definitions.hex_4e.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_Unfold
import Definitions.hex_a6.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HinfCpt
import Definitions.hex_24.hex_71.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxAsm
import Definitions.hex_4b.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HModelAllOf
import Definitions.hex_82.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_LevelClauseAdaptedBasis
import Definitions.hex_b6.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdaptRed
import Definitions.hex_de.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_AdaptedBasisEveryPlace
import Definitions.hex_be.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MassUnfoldGenHolds
import Definitions.hex_68.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_IsHermNDOfSetting
import Definitions.hex_68.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ContinuousSplitA
import Definitions.hex_64.hex_b2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MassDataColumns
import Theorems.hex_ce.hex_8c.Thm_PIW_MassDataColumns_haar_ratio_eq_relIndex
import Theorems.hex_d2.hex_4b.Thm_MassDataMassesW_fdExistsH_holds
import Theorems.hex_41.hex_c2.Thm_MassDataMassesW_massUnfoldGen_holds
import Theorems.hex_79.hex_03.Thm_MassDataMassesW_volHTie_holds
import Theorems.hex_a1.hex_e2.Thm_P2M_PIW_MassDataColumns_colsDimStep_of__7f83ece10b74
import Theorems.hex_02.hex_f3.Thm_PIW_MassDataColumns_adapted_basis_every_place
import Theorems.hex_6f.hex_31.Thm_PIW_MassDataColumns_classCountStep_of
import Theorems.hex_9f.hex_f6.Thm_PIW_MassDataColumns_class_sets_equal_card
import Theorems.hex_26.hex_fb.Thm_PIW_MassDataColumns_colsIdxStep_of
import Theorems.hex_69.hex_f6.Thm_PIW_MassDataColumns_hAdaptAll_of
import Theorems.hex_c7.hex_8c.Thm_PIW_MassDataColumns_hModelAll_of
import Theorems.hex_0c.hex_dc.Thm_PIW_MassDataColumns_hinfCompact_of
import Theorems.hex_70.hex_ae.Thm_PIW_MassDataColumns_idxCountStep_of_modelAll
import Theorems.hex_a4.hex_cd.Thm_PIW_MassDataColumns_idxGroupStep_of
import Theorems.hex_58.hex_62.Thm_PIW_MassDataColumns_idxTopStep_of
import Theorems.hex_32.hex_fc.Thm_PIW_MassDataColumns_kfBridgeStep_of_adBridgeK
import Theorems.hex_7d.hex_13.Thm_PIW_MassDataColumns_level_clause_adapted_basis
import Theorems.hex_b9.hex_e2.Thm_PIW_MassDataColumns_massDataColumns_of
import Theorems.hex_d5.hex_1b.Thm_PIW_MassDataColumns_openCompactStep_of
import Theorems.hex_78.hex_2b.Thm_PIW_MassDataColumns_stabilizers_trivial_of_neat
import Theorems.hex_e5.hex_8c.Thm_PIW_MassDataColumns_unfoldGenStep_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW.MassDataColumns
theorem _root_.solution (hAI : ∀ I : Formalism.MainNotions.S.AutInst, Formalism.L2.SG.AdBridge.AdBridgeIso I)
    (hGF : ∀ I : Formalism.MainNotions.S.AutInst, Formalism.L2.SG.AdBridge.AdBridgeGF I)
    (hAK : ∀ I : Formalism.MainNotions.S.AutInst, Formalism.L2.SG.AdBridge.AdBridgeK I) (hN : NeatKuStep) (hF : ClassFinStep)
    (hE : FinHAHomeo) (hK2 : LevelOpenCompact) (hKc : KsetCompactAll) (hInf : InfHAHomeo) (hHS : HStepInf)
    (hHC : HinfCompactBundle) :
    ∀ {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I)
      (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf) (u u' : D.what₂.Word)
      (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E)
      (L : Formalism.L2.SG.TypedSets.LocIn (Formalism.L2.SG.TypedSets.TypX X)) (A : Formalism.L2.SG.TypedSets.AnIn),
      Formalism.L2.SG.TypedSets.InColumnsAt X hb hK FdN FdN' u u' X0 L A := by
  have hO : OpenCompactStep := openCompactStep_of hE hK2 hKc
  have hG : IdxGroupStep := idxGroupStep_of (kfBridgeStep_of_adBridgeK hAK)
  have hU : UnfoldGenStep :=
    unfoldGenStep_of MassDataMassesW.massUnfoldGen_holds (hinfCompact_of hAI hInf hHS hHC)
      MassDataMassesW.fdExistsH_holds MassDataMassesW.volHTie_holds
  have hC : ClassCountStep' := classCountStep_of class_sets_equal_card stabilizers_trivial_of_neat hU hG hO
  have hCount : IdxCountStep :=
    idxCountStep_of_modelAll (hModelAll_of (hAdaptAll_of adapted_basis_every_place) level_clause_adapted_basis)
  intro D X hb hK FdN FdN' u u' X0 L A
  exact massDataColumns_of (colsDimStep_of' hGF hN hF hC)
    (colsIdxStep_of haar_ratio_eq_relIndex hG (idxTopStep_of hO) hCount) X hb hK FdN FdN' u u' X0 L A
