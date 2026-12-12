-- Prove2me | Theorems.hex_3f.hex_dd.Thm_PositivityTheory_SiegelWeilFormula_Ldexa_incM_b
-- name    : PositivityTheory.SiegelWeilFormula.Ldexa.incM_b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:37:50.400482+00:00
-- url     : https://prove2.me/theorems/3fdd4fce-25ec-57e6-9e68-508495cf3362
-- title:
--   Ldexa: inc M b
-- statement:
--   The Ldexa construction uses the inc M b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/BilinearFormExamples/MapCAMul.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/BilinearFormExamples/MapCAMul.lean#L38-L40

import Definitions.hex_c4.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SDarb
import Definitions.hex_9c.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_BilinearFormExamples_BfEqSumRight
import Definitions.hex_05.hex_f0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_BilinearFormExamples_MapCAMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ldexa
open PositivityTheory.SiegelWeilFormula.Ald
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {m n : ℕ}

theorem PositivityTheory.SiegelWeilFormula.Ldexa.incM_b (b : GL (Fin n ⊕ Fin n) E) :
    (incM F b.1)ᵀ = Matrix.fromRows (incM F b.1.toCols₁)ᵀ (incM F b.1.toCols₂)ᵀ := by sorry
