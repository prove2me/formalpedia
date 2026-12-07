-- Prove2me | Theorems.hex_41.hex_db.Thm_P2M_PositivityTheory_SiegelWeilFormula_KK_evI_neg__1865a69bf1ec
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KK_evI_neg__1865a69bf1ec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:42:49.179727+00:00
-- url     : https://prove2.me/theorems/41db8d6a-2776-5f69-a4b4-03493786aaa4
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KK ev I neg  1865a69bf1ec: P2 M Positivity Theory Siegel Weil Formula KK ev I neg  1865a69bf1ec
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KK ev I neg  1865a69bf1ec construction uses the P2 M Positivity Theory Siegel Weil Formula KK ev I neg  1865a69bf1ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/CharacterQuadraticDerivativeZero.lean#L371-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/CharacterQuadraticDerivativeZero.lean#L371-L371

import Definitions.hex_a4.hex_87.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_KFinOfMem
import Definitions.hex_80.hex_9f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsIsGauss
import Definitions.hex_b9.hex_d2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_CharacterQuadraticDerivativeZero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (d : SD σ)
variable {d}

theorem P2M_PositivityTheory_SiegelWeilFormula_KK_evI_neg__1865a69bf1ec (a : AF F) : evI F (-a) = -evI F a := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KK».«evI_neg'» := P2M_PositivityTheory_SiegelWeilFormula_KK_evI_neg__1865a69bf1ec
