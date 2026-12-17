-- Prove2me | Theorems.hex_13.hex_51.Thm_PositivityTheory_SiegelWeilFormula_Ald_SliceP_exists_sb_one
-- name    : PositivityTheory.SiegelWeilFormula.Ald.SliceP.exists_sb_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:51:01.637274+00:00
-- url     : https://prove2.me/theorems/135131ee-657f-5edb-8d9e-d21a2a6252e6
-- title:
--   Slice P: exists sb one
-- statement:
--   The Slice P construction uses the exists sb one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/ExistsSchwartzOneCpt.lean#L103-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/ExistsSchwartzOneCpt.lean#L103-L107

import Definitions.hex_ba.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SliceFacts
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_09.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterInvariantAdelicFormEqMulEvalZero
import Definitions.hex_ef.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarAdelicVectorsBoundsPureTensorsSlices
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_de.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ExistsSchwartzOneCpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald
open PositivityTheory.SiegelWeilFormula.Ald.SliceP
variable {F : Type} [Field F] [NumberField F]

theorem PositivityTheory.SiegelWeilFormula.Ald.SliceP.exists_sb_one (κ : Type) [Fintype κ] : ∃ g ∈ SB (κ → Af F), g 0 = 1 := by sorry
