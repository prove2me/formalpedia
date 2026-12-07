-- Prove2me | Theorems.hex_00.hex_3a.Thm_PositivityTheory_SiegelWeilFormula_Ald_Ldx_adaptedChar
-- name    : PositivityTheory.SiegelWeilFormula.Ald.Ldx.adaptedChar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:01:09.786428+00:00
-- url     : https://prove2.me/theorems/003aa515-06fe-5b1d-a1cf-5ba11f8e8335
-- title:
--   Ldx: adapted Char
-- statement:
--   The Ldx construction uses the adapted Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/DiagonalColumns/AdChar.lean#L28-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/DiagonalColumns/AdChar.lean#L28-L46

import Definitions.hex_ae.hex_26.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SiegelD
import Definitions.hex_78.hex_72.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DiagonalColumns_AdChar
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
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald PositivityTheory.SiegelWeilFormula.Ald.Ldx
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.SiegelWeilFormula.Ald.Ldx.adaptedChar : AdaptedChar := by sorry
