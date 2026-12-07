-- Prove2me | Theorems.hex_34.hex_75.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ald_cancel_r__e90ea4b26c2d
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Ald_cancel_r__e90ea4b26c2d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:57:13.422795+00:00
-- url     : https://prove2.me/theorems/3475e7b9-6e4f-58ae-8f89-f4f2f2126716
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Ald cancel r  e90ea4b26c2d: P2 M Positivity Theory Siegel Weil Formula Ald cancel r  e90ea4b26c2d
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Ald cancel r  e90ea4b26c2d construction uses the P2 M Positivity Theory Siegel Weil Formula Ald cancel r  e90ea4b26c2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/SiegelC.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/SiegelC.lean#L27-L29

import Definitions.hex_4a.hex_a6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SiegelB
import Definitions.hex_ae.hex_7a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SiegelC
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
set_option linter.unusedSimpArgs false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_Ald_cancel_r__e90ea4b26c2d {ι κ : Type} [Fintype ι] [DecidableEq ι] (b : GL ι E) (X : Matrix κ ι (AE F E)) :
    X * incM F b.1 * incM F (b⁻¹).1 = X := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Ald».«cancel_r'» := P2M_PositivityTheory_SiegelWeilFormula_Ald_cancel_r__e90ea4b26c2d
