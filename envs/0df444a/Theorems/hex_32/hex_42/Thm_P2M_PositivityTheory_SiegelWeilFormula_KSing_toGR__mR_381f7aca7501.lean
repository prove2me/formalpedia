-- Prove2me | Theorems.hex_32.hex_42.Thm_P2M_PositivityTheory_SiegelWeilFormula_KSing_toGR__mR_381f7aca7501
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KSing_toGR__mR_381f7aca7501
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:30:42.939989+00:00
-- url     : https://prove2.me/theorems/3242f678-04b1-5de3-812b-777682dec39c
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KSing to GR  m R 381f7aca7501: P2 M Positivity Theory Siegel Weil Formula KSing to GR  m R 381f7aca7501
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KSing to GR  m R 381f7aca7501 construction uses the P2 M Positivity Theory Siegel Weil Formula KSing to GR  m R 381f7aca7501 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SingularHermitian/ContinuousMkG.lean#L41-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SingularHermitian/ContinuousMkG.lean#L41-L41

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_60.hex_b7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_TsContinuousNU
import Definitions.hex_d3.hex_ec.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SingularHermitian_ContinuousMkG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KSing
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ}

theorem P2M_PositivityTheory_SiegelWeilFormula_KSing_toGR__mR_381f7aca7501 (y : GR n) : toGR' (mR y) = y := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KSing».«toGR'_mR» := P2M_PositivityTheory_SiegelWeilFormula_KSing_toGR__mR_381f7aca7501
