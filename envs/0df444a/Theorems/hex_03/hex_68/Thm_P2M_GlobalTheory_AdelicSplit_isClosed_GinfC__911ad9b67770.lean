-- Prove2me | Theorems.hex_03.hex_68.Thm_P2M_GlobalTheory_AdelicSplit_isClosed_GinfC__911ad9b67770
-- name    : P2M_GlobalTheory_AdelicSplit_isClosed_GinfC__911ad9b67770
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T00:08:13.426563+00:00
-- url     : https://prove2.me/theorems/0368c7d8-07b3-5f44-a759-725455e21994
-- title:
--   P2 M Global Theory Adelic Split is Closed Ginf C  911ad9b67770: P2 M Global Theory Adelic Split is Closed Ginf C  911ad9b67770
-- statement:
--   The P2 M Global Theory Adelic Split is Closed Ginf C  911ad9b67770 construction uses the P2 M Global Theory Adelic Split is Closed Ginf C  911ad9b67770 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryAdelicInfFinSplitPeriodsUnimodular.lean#L153-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryAdelicInfFinSplitPeriodsUnimodular.lean#L153-L153

import Mathlib
import Definitions.hex_37.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLastX
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_aa.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariant
import Definitions.hex_01.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientIntegrationFormulaDiscreteSubgroupLeft
import Definitions.hex_e8.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_T2SpaceCmHostAdeles
import Definitions.hex_2c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentAnisotropicProjectionEqOne
import Definitions.hex_f8.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiGroupSplitRealFiniteStatement
import Definitions.hex_22.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselGroupSplitRealFiniteStatement
import Definitions.hex_92.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiGroupHaarIsMulRightInvariantStatement
import Definitions.hex_11.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselGroupHaarIsMulRightInvariantStatement
import Definitions.hex_5b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicInfFinSplitPeriodsUnimodular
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdelicSplit
open scoped NNReal ENNReal
open GlobalTheory.AdelicU
variable {D : D7}

theorem P2M_GlobalTheory_AdelicSplit_isClosed_GinfC__911ad9b67770 (V : HSp D) : IsClosed (GinfC V : Set (GA D V)) := by sorry

alias «GlobalTheory».«AdelicSplit».«isClosed_GinfC'» := P2M_GlobalTheory_AdelicSplit_isClosed_GinfC__911ad9b67770
