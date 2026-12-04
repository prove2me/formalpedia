-- Prove2me | solution 1 for Formalism.L2.SG.ThmSOwn.rowsTieP_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:53:54.545693+00:00
-- url     : https://prove2.me/submissions/911ae2a5-84e1-4f6e-915b-ac424a2f1315

import Mathlib
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_d0.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormalizingConstantEq
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_c0.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
import Definitions.hex_82.hex_9f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCountE
import Definitions.hex_1d.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_SpectralTiesReal
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_96.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremSRecursion
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_dd.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfAll
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Definitions.hex_95.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_NatSmulMulEq
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_ea.hex_05.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DegreeRatioFormulaStatement
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Theorems.hex_c6.hex_d0.Thm_Formalism_L2_SG_ThmSOwn_splitsCompl_of_equiv
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_07.hex_8d.Thm_Formalism_L2_SG_Closed_level_subgroup_is_group
import Theorems.hex_93.hex_4b.Thm_Formalism_L2_SG_Closed_level_subgroup_properties
import Theorems.hex_64.hex_73.Thm_Formalism_L2_SG_Pf_BunA_unit_mul_star
import Theorems.hex_42.hex_90.Thm_Formalism_L2_SG_Pf_BunEx_unipotence_mod_g
import Theorems.hex_e3.hex_3f.Thm_Formalism_L2_SG_PoincareInHH_Cut_level_subgroup_isClopen
import Theorems.hex_be.hex_07.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_bwd
import Theorems.hex_ca.hex_9b.Thm_Formalism_MainNotions_BridgeLemma_sza_r_eq
import Theorems.hex_43.hex_33.Thm_Formalism_MainNotions_S_Inh_aut_rowsTie_iff
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e0.hex_41.Thm_PI_ET_HornW_unit_mul_star
import Theorems.hex_56.hex_9b.Thm_PI_InSClassConstW_e_eq
import Theorems.hex_e5.hex_d2.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_e_eq
import Theorems.hex_ab.hex_7c.Thm_PI_WAU_Cpt_isCompact_Kset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.ThmSOwn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.ThmSOwn
theorem _root_.solution {D : D7} (T : Formalism.L2.SG.SpectralTiesReal.STies D) : CountE.RowsTieP CountE.PLev D T.X.B := by
  have hK := Formalism.L2.SG.Closed.level_subgroup_is_group T.X
  have hKL := Formalism.L2.SG.Closed.level_subgroup_properties T.X
  have hcl := Formalism.L2.SG.PoincareInHH.Cut.level_subgroup_isClopen T.X hK hKL
  refine ⟨(Formalism.MainNotions.S.Inh.aut_rowsTie_iff D T.X.B).2 ⟨⟨T.X.pl, T.autTie⟩, fun h => ?_⟩,
    Formalism.L2.SG.Count.levelSubgroupOfCharacter T.X hK, T.X.chi2, hcl.isOpen,
    (PI.WAU.Cpt.isCompact_Kset T.X.B.I).of_isClosed_subset hcl.isClosed hKL.2.1, hKL.2.1, ?_,
    fun k hk k' hk' => hK.2.2.2.1 k hk k' hk', fun k hk => hK.2.2.2.2 k hk, fun x => ?_⟩
  · rw [T.X.g0_eq]; exact splitsCompl_of_equiv T.X.ιE h
  · have hg0 := (D.host.g_prime 0).pos
    have hg1 := (D.host.g_prime 1).pos
    have hn : 2 * D.R.rS + D.R.k + 1 ≤ T.X.B.I.n := by
      rw [T.X.n_eq, Formalism.MainNotions.BridgeLemma.sza_r_eq]; omega
    refine Formalism.L2.SG.Pf.BunEx.unipotence_mod_g T.X.B.I T.X.B.g T.X.B.g₀ T.X.e0 T.X.f0 T.X.z0 T.X.bw T.X.bwd T.X.ew
      (by rw [T.X.g_eq]; exact Nat.mul_pos hg0 hg1) (by rw [T.X.g_eq, T.X.g0_eq]; exact dvd_mul_right _ _) hn
      T.X.vectorsInLattice T.X.gramIntegral T.X.formsAtZero T.X.weightVectorsIntegral T.X.ew_idem T.X.ew_orth T.X.ew_int T.X.bw_w T.X.bwd_w T.X.bw_dual
      T.X.latticeSpan
  · rw [T.X.e_eq x]
    split_ifs with h1 h2 h2
    · rw [inv_eq_of_mul_eq_one_right (Formalism.L2.SG.Pf.BunA.unit_mul_star (hK.2.2.2.2 x h1))]
      rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl
end Formalism.L2.SG.ThmSOwn
