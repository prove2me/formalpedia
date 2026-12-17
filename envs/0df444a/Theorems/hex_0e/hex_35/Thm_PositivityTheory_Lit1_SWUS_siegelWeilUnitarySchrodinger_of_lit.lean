-- Prove2me | Theorems.hex_0e.hex_35.Thm_PositivityTheory_Lit1_SWUS_siegelWeilUnitarySchrodinger_of_lit
-- name    : PositivityTheory.Lit1.SWUS.siegelWeilUnitarySchrodinger_of_lit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:55:10.890614+00:00
-- url     : https://prove2.me/theorems/0e35703f-de7b-5a0a-9c96-738a4f3de3b6
-- title:
--   SWUS: siegel Weil Unitary Schrodinger of lit
-- statement:
--   The SWUS construction uses the siegel Weil Unitary Schrodinger of lit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SiegelWeilSchrodinger/Bridge.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SiegelWeilSchrodinger/Bridge.lean#L21-L32

import Definitions.hex_e6.hex_bb.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SiegelWeilSchrodinger_SiegelWeilUnitarySchrodingerLit
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_8b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilSchrodingerRealParameter
import Definitions.hex_bf.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegrableStandardPairThetaWeilRangeStatement
import Definitions.hex_90.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__LeftInvOfIsSection_df7d465536a8a8e8
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_23.hex_85.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilThetaConvergence_WeilThetaConvergenceOfSiegelSet
import Definitions.hex_95.hex_a2.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SiegelWeilSchrodinger_Bridge
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw GlobalTheory.Core.Rk.SW GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Lit1 PositivityTheory.Lit1.SWUS

theorem PositivityTheory.Lit1.SWUS.siegelWeilUnitarySchrodinger_of_lit :
    GlobalTheory.Published.SiegelWeilUnitarySchrodingerLit → GlobalTheory.Published.WeilThetaConvergence →
      GlobalTheory.Published.SiegelWeilUnitarySchrodinger := by sorry
