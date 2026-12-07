-- Prove2me | Theorems.hex_2a.hex_a8.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ald_trace_mul_single__b05f6dbc2f1d
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Ald_trace_mul_single__b05f6dbc2f1d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:57:44.90749+00:00
-- url     : https://prove2.me/theorems/2aa8f8f7-e9dd-5121-bf6e-073d37160c3e
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Ald trace mul single  b05f6dbc2f1d: P2 M Positivity Theory Siegel Weil Formula Ald trace mul single  b05f6dbc2f1d
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Ald trace mul single  b05f6dbc2f1d construction uses the P2 M Positivity Theory Siegel Weil Formula Ald trace mul single  b05f6dbc2f1d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/ChartB.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/ChartB.lean#L15-L17

import Definitions.hex_ad.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ChartA
import Definitions.hex_f0.hex_de.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ChartB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald
set_option linter.unusedSectionVars false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_Ald_trace_mul_single__b05f6dbc2f1d {m k : ℕ} (A : Matrix (Fin k) (Fin m) (AE F E)) (a : Fin m) (c : Fin k) (z : AE F E) :
    (A * Matrix.single a c z).trace = A c a * z := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Ald».«trace_mul_single'» := P2M_PositivityTheory_SiegelWeilFormula_Ald_trace_mul_single__b05f6dbc2f1d
