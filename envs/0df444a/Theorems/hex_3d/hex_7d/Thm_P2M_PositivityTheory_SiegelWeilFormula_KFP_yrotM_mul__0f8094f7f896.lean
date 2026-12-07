-- Prove2me | Theorems.hex_3d.hex_7d.Thm_P2M_PositivityTheory_SiegelWeilFormula_KFP_yrotM_mul__0f8094f7f896
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KFP_yrotM_mul__0f8094f7f896
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:22:06.418486+00:00
-- url     : https://prove2.me/theorems/3d7d1fd1-75d9-579f-afc3-c0579f5d5193
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KFP yrot M mul  0f8094f7f896: P2 M Positivity Theory Siegel Weil Formula KFP yrot M mul  0f8094f7f896
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KFP yrot M mul  0f8094f7f896 construction uses the P2 M Positivity Theory Siegel Weil Formula KFP yrot M mul  0f8094f7f896 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealAdelicFockSpace/RotVac.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealAdelicFockSpace/RotVac.lean#L44-L47

import Definitions.hex_bf.hex_f1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_FinOneMulEqZeroIff
import Definitions.hex_56.hex_d1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_LocAddOf
import Definitions.hex_83.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_LiftExOf
import Definitions.hex_35.hex_d9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_ProdGenMem
import Definitions.hex_61.hex_ea.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_RotVac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical InnerProductSpace
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open Matrix
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFP
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_KFP_yrotM_mul__0f8094f7f896 (n : ℕ) (s : ℤˣ) (t t' : ℝ) : yrotM n s t * yrotM n s t' = yrotM n s (t + t') := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KFP».«yrotM_mul'» := P2M_PositivityTheory_SiegelWeilFormula_KFP_yrotM_mul__0f8094f7f896
