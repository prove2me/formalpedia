-- Prove2me | Theorems.hex_2d.hex_9c.Thm_PositivityTheory_SiegelWeilFormula_Ald_Asc_Bf_zero_left
-- name    : PositivityTheory.SiegelWeilFormula.Ald.Asc.Bf_zero_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T02:54:33.117923+00:00
-- url     : https://prove2.me/theorems/2d9c73a3-0022-56d9-839e-54e08173cc89
-- title:
--   Asc: Bf zero left
-- statement:
--   The Asc construction uses the Bf zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/DiagonalColumnInclusion/IncMDiagCols.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/DiagonalColumnInclusion/IncMDiagCols.lean#L31-L33

import Definitions.hex_ba.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_PartCharInv
import Definitions.hex_4b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinateChangeRealisedWithDoubleStatement
import Definitions.hex_b6.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterInvariantAdelicFormEqMulEvalZeroStatement
import Definitions.hex_28.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOriginStatement
import Definitions.hex_70.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairConverse
import Definitions.hex_bb.hex_62.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_DiagonalColumnInclusion_IncMDiagCols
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
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald PositivityTheory.SiegelWeilFormula.Ald.Asc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.SiegelWeilFormula.Ald.Asc.Bf_zero_left {m n : ℕ} (σ : E →ₐ[F] E) (J : Matrix (Fin m) (Fin m) E) (Z : Mx F E m n) :
    Bf σ J 0 Z = 0 := by sorry
