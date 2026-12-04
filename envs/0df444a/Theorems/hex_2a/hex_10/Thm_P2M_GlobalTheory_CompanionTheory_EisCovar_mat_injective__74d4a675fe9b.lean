-- Prove2me | Theorems.hex_2a.hex_10.Thm_P2M_GlobalTheory_CompanionTheory_EisCovar_mat_injective__74d4a675fe9b
-- name    : P2M_GlobalTheory_CompanionTheory_EisCovar_mat_injective__74d4a675fe9b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:33:26.72069+00:00
-- url     : https://prove2.me/theorems/2a1016b6-704a-5389-a309-c1d9d26e77c1
-- title:
--   P2 M Global Theory Companion Theory Eis Covar mat injective  74d4a675fe9b: P2 M Global Theory Companion Theory Eis Covar mat injective  74d4a675fe9b
-- statement:
--   The P2 M Global Theory Companion Theory Eis Covar mat injective  74d4a675fe9b construction uses the P2 M Global Theory Companion Theory Eis Covar mat injective  74d4a675fe9b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockMatrixMul.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockMatrixMul.lean#L40-L41

import Mathlib
import Definitions.hex_cf.hex_52.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_HeisSch
import Definitions.hex_98.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMatrixMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisCovar
variable {D : D7} {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_EisCovar_mat_injective__74d4a675fe9b : Function.Injective (mat : G D n → Mx D (n + n) (n + n)) := by sorry

alias «GlobalTheory».«CompanionTheory».«EisCovar».«mat_injective'» := P2M_GlobalTheory_CompanionTheory_EisCovar_mat_injective__74d4a675fe9b
