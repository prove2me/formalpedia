-- Prove2me | Theorems.hex_33.hex_d4.Thm_P2M_PositivityTheory_PfSWUS_SwMatch_matchMono_of__2c16394dba93
-- name    : P2M_PositivityTheory_PfSWUS_SwMatch_matchMono_of__2c16394dba93
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:57:52.216367+00:00
-- url     : https://prove2.me/theorems/33d45d61-7504-5c76-ae5a-5653c73191c4
-- title:
--   P2 M Positivity Theory Pf SWUS Sw Match match Mono of  2c16394dba93: P2 M Positivity Theory Pf SWUS Sw Match match Mono of  2c16394dba93
-- statement:
--   The P2 M Positivity Theory Pf SWUS Sw Match match Mono of  2c16394dba93 construction uses the P2 M Positivity Theory Pf SWUS Sw Match match Mono of  2c16394dba93 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/SchrodingerMatching/Assembly.lean#L17-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/SchrodingerMatching/Assembly.lean#L17-L57

import Definitions.hex_6b.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_SchrodingerMatching_WhitSide
import Definitions.hex_75.hex_ba.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_SchrodingerMatching_Assembly
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.PfSWUS PositivityTheory.PfSWUS.SwMatch
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd GlobalTheory.CompanionTheory.SiegelND
set_option maxHeartbeats 1000000

theorem P2M_PositivityTheory_PfSWUS_SwMatch_matchMono_of__2c16394dba93 (hψ : PsiPlaces) (hR : RealMatch) (hRc : RealConj) (hH : HeightWN) (hF : FinMatch)
    (hM : ConjMod) (hT : ValueSide) (hU : Unfold) (hK : HeightKInv) (hA : HaarFam) : MatchMono := by sorry

alias «PositivityTheory».«PfSWUS».«SwMatch».«matchMono_of'» := P2M_PositivityTheory_PfSWUS_SwMatch_matchMono_of__2c16394dba93
