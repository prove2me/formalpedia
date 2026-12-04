-- Prove2me | Theorems.hex_2a.hex_de.Thm_P2M_GlobalTheory_CompanionTheory_EisCovar_mat_mul__fc44919412b2
-- name    : P2M_GlobalTheory_CompanionTheory_EisCovar_mat_mul__fc44919412b2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:32:23.930589+00:00
-- url     : https://prove2.me/theorems/2ade4d6b-c3e5-5c50-a3e1-d3a3f79107d2
-- title:
--   P2 M Global Theory Companion Theory Eis Covar mat mul  fc44919412b2: P2 M Global Theory Companion Theory Eis Covar mat mul  fc44919412b2
-- statement:
--   The P2 M Global Theory Companion Theory Eis Covar mat mul  fc44919412b2 construction uses the P2 M Global Theory Companion Theory Eis Covar mat mul  fc44919412b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockMatrixMul.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockMatrixMul.lean#L28-L29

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

theorem P2M_GlobalTheory_CompanionTheory_EisCovar_mat_mul__fc44919412b2 (g h : G D n) : mat (g * h) = mat g * mat h := by sorry

alias «GlobalTheory».«CompanionTheory».«EisCovar».«mat_mul'» := P2M_GlobalTheory_CompanionTheory_EisCovar_mat_mul__fc44919412b2
