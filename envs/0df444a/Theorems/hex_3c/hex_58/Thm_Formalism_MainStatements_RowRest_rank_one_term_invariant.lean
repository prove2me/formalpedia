-- Prove2me | Theorems.hex_3c.hex_58.Thm_Formalism_MainStatements_RowRest_rank_one_term_invariant
-- name    : Formalism.MainStatements.RowRest.rank_one_term_invariant
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:47:48.17375+00:00
-- url     : https://prove2.me/theorems/3c585806-e3b7-5df1-99a1-d52889e190ac
-- title:
--   Row Rest: rank one term invariant
-- statement:
--   The Row Rest construction uses the rank one term invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UniformLocalFormulas/RankOneTermInvariant.lean#L72-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UniformLocalFormulas/RankOneTermInvariant.lean#L72-L88

import Definitions.hex_ca.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocNorm
import Definitions.hex_2f.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocJEqMeas
import Definitions.hex_39.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RMeasP
import Definitions.hex_7a.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotMeas
import Definitions.hex_57.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStRel
import Definitions.hex_08.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPfLoc
import Definitions.hex_93.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PiMeasureScaling
import Definitions.hex_50.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RootPatterns
import Definitions.hex_7c.hex_14.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_UniformLocalSums_IntegralEqOfQuotientMeasuresBesselUnitaryImports
import Definitions.hex_2a.hex_a7.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_UniformLocalSums_UnipotentRadicalInterConjugateClosedUnimodularIm
import Definitions.hex_5f.hex_a9.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_UniformLocalSums_BesselRootMeasureIndependentOfChoicesImports
import Definitions.hex_01.hex_2b.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_RankOneTermInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal InnerProductSpace
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.L2.SG Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
  Formalism.L2.SG.RealObj Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocJEq Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.RealConjugatorData
open Formalism Formalism.MainStatements Formalism.MainStatements.RowRest
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}

theorem Formalism.MainStatements.RowRest.rank_one_term_invariant (u u' : D.what₂.Word) {w : Point D.host.E (D.R.rS + 1)} (hw : JointQuot.OkPt X u u' w)
    (v : InfinitePlace X.B.I.F) {s : Formalism.REAL.UJ (X.B.I.ε v)} (hs : s ∈ JointQuot.StV X u u' (gamW X u u' w) v)
    (z : Formalism.REAL.UJ (X.B.I.ε v)) :
    TermOp.rk1 (X.Wloc u v (s * z)) (X.Wloc u' v ((gamW X u u' w v)⁻¹ * (s * z))) =
      TermOp.rk1 (X.Wloc u v z) (X.Wloc u' v ((gamW X u u' w v)⁻¹ * z)) := by sorry
