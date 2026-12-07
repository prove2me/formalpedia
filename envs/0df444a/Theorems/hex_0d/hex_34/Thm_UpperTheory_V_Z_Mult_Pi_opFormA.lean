-- Prove2me | Theorems.hex_0d.hex_34.Thm_UpperTheory_V_Z_Mult_Pi_opFormA
-- name    : UpperTheory.V.Z.Mult.Pi.opFormA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:56:06.620603+00:00
-- url     : https://prove2.me/theorems/0d34f742-9091-5dd5-bf66-4443b5b1d8c1
-- title:
--   Pi: op Form A
-- statement:
--   The Pi construction uses the op Form A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/MultiplicityOne/HeckeIntegrability/OpFormA.lean#L154-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/MultiplicityOne/HeckeIntegrability/OpFormA.lean#L154-L217

import Definitions.hex_75.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_MultiplicityOne_HeckeIntegrability_LiftFactorization
import Definitions.hex_95.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PCompat
import Definitions.hex_a3.hex_20.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PActLoc
import Definitions.hex_ec.hex_b6.Def_Development_DiscreteGroups_PiInvariants_CasimirInfinity_CasInfOfIm
import Definitions.hex_fa.hex_e7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_LogAbsEqLogIdeleNorm
import Definitions.hex_f7.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_MultiplicityOne_HeckeIntegrability_OpFormA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Measure
open GlobalTheory.CuspRep
open PositivityTheory.RgTw (G)
open UpperTheory.V.Z.GSp4Splitting PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD PositivityTheory.Rg.BcB.Desc
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH PositivityTheory.Rg.BcB.CG.lc_G PositivityTheory.Rg.BcB.CG.sc_G PositivityTheory.Rg.BcB.CG.lc_GLf
  PositivityTheory.Rg.BcB.CG.sc_GLf PositivityTheory.Rg.BcB.CG.t2_GL_finite_adeles PositivityTheory.Rg.BcB.CG.borelSpaceH
open PositivityTheory.Rg.BcB.CG

theorem UpperTheory.V.Z.Mult.Pi.opFormA :
    LocAct → UpperTheory.V.Z.Mult.Pi.OpFormA := by sorry
