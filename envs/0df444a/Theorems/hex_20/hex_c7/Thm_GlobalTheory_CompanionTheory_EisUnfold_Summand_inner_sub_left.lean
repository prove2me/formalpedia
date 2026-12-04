-- Prove2me | Theorems.hex_20.hex_c7.Thm_GlobalTheory_CompanionTheory_EisUnfold_Summand_inner_sub_left
-- name    : GlobalTheory.CompanionTheory.EisUnfold.Summand.inner_sub_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:01:31.635581+00:00
-- url     : https://prove2.me/theorems/20c7ad89-a138-503a-a818-2a163048f8ec
-- title:
--   Summand: inner sub left
-- statement:
--   The Summand construction uses the inner sub left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockWeilActionThetaUnfolding.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockWeilActionThetaUnfolding.lean#L39-L42

import Mathlib
import Definitions.hex_af.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColJoinColLColR
import Definitions.hex_6c.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockWeilActionThetaUnfolding
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner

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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisUnfold
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisUnfold GlobalTheory.CompanionTheory.EisUnfold.Summand
variable {D : D7}

theorem GlobalTheory.CompanionTheory.EisUnfold.Summand.inner_sub_left (V : HSp D) {n : ℕ} (x x' y : Mx D V.rank n) :
    GlobalTheory.StdUnn.inner V (x - x') y = GlobalTheory.StdUnn.inner V x y - GlobalTheory.StdUnn.inner V x' y := by sorry
