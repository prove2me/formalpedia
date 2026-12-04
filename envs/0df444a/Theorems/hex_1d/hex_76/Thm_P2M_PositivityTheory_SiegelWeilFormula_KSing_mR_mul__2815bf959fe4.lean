-- Prove2me | Theorems.hex_1d.hex_76.Thm_P2M_PositivityTheory_SiegelWeilFormula_KSing_mR_mul__2815bf959fe4
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KSing_mR_mul__2815bf959fe4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:30:11.31972+00:00
-- url     : https://prove2.me/theorems/1d76ea7a-c3e3-56d7-b7a6-df71863a717a
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KSing m R mul  2815bf959fe4: P2 M Positivity Theory Siegel Weil Formula KSing m R mul  2815bf959fe4
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KSing m R mul  2815bf959fe4 construction uses the P2 M Positivity Theory Siegel Weil Formula KSing m R mul  2815bf959fe4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SingularHermitian/ContinuousMkG.lean#L53-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SingularHermitian/ContinuousMkG.lean#L53-L53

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

theorem P2M_PositivityTheory_SiegelWeilFormula_KSing_mR_mul__2815bf959fe4 (y y' : GR n) : mR (y * y') = mR y * mR y' := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KSing».«mR_mul'» := P2M_PositivityTheory_SiegelWeilFormula_KSing_mR_mul__2815bf959fe4
