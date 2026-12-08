-- Prove2me | Theorems.hex_07.hex_8e.Thm_P2M_GlobalTheory_CompanionTheory_WSum_compAt_mul__e901a7ebe892
-- name    : P2M_GlobalTheory_CompanionTheory_WSum_compAt_mul__e901a7ebe892
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T22:17:27.328119+00:00
-- url     : https://prove2.me/theorems/078e1529-c666-5050-96fd-0f2d9b18a1a4
-- title:
--   P2 M Global Theory Companion Theory WSum comp At mul  e901a7ebe892: P2 M Global Theory Companion Theory WSum comp At mul  e901a7ebe892
-- statement:
--   The P2 M Global Theory Companion Theory WSum comp At mul  e901a7ebe892 construction uses the P2 M Global Theory Companion Theory WSum comp At mul  e901a7ebe892 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanMultiplierTemperate.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanMultiplierTemperate.lean#L71-L74

import Mathlib
import Definitions.hex_46.hex_29.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_BigCellDefs
import Definitions.hex_e3.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRs
import Definitions.hex_20.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMultiplierTemperate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.CompanionTheory.WSum
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WSum
variable {D : D7} {r : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_WSum_compAt_mul__e901a7ebe892 (θ : InfFam D) (τ : D.what₂.Tau) {l m n : ℕ} (x : Mx D l m) (y : Mx D m n) :
    compAt θ τ (HMul.hMul x y : Mx D l n) = compAt θ τ x * compAt θ τ y := by sorry

alias «GlobalTheory».«CompanionTheory».«WSum».«compAt_mul'» := P2M_GlobalTheory_CompanionTheory_WSum_compAt_mul__e901a7ebe892
