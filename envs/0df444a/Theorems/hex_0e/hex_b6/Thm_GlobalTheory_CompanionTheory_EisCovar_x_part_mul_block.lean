-- Prove2me | Theorems.hex_0e.hex_b6.Thm_GlobalTheory_CompanionTheory_EisCovar_x_part_mul_block
-- name    : GlobalTheory.CompanionTheory.EisCovar.x_part_mul_block
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:32:50.925957+00:00
-- url     : https://prove2.me/theorems/0eb63986-3527-56f3-a1c9-13df0136ce77
-- title:
--   Eis Covar: x part mul block
-- statement:
--   The Eis Covar construction uses the x part mul block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockMatrixMul.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockMatrixMul.lean#L43-L49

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

theorem GlobalTheory.CompanionTheory.EisCovar.x_part_mul_block {m : ℕ} (v : Mx D m (n + n)) (A B C E : Mx D n n) :
    xPart (HMul.hMul v (blk4 A B C E) : Mx D m (n + n)) = HMul.hMul (xPart v) A + HMul.hMul (yPart v) C := by sorry
