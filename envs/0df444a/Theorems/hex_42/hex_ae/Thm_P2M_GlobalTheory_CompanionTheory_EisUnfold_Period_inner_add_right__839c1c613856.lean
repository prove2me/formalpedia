-- Prove2me | Theorems.hex_42.hex_ae.Thm_P2M_GlobalTheory_CompanionTheory_EisUnfold_Period_inner_add_right__839c1c613856
-- name    : P2M_GlobalTheory_CompanionTheory_EisUnfold_Period_inner_add_right__839c1c613856
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:59:16.411777+00:00
-- url     : https://prove2.me/theorems/42ae039d-8c0a-5d7b-a883-d0ac0f589481
-- title:
--   P2 M Global Theory Companion Theory Eis Unfold Period inner add right  839c1c613856: P2 M Global Theory Companion Theory Eis Unfold Period inner add right  839c1c613856
-- statement:
--   The P2 M Global Theory Companion Theory Eis Unfold Period inner add right  839c1c613856 construction uses the P2 M Global Theory Companion Theory Eis Unfold Period inner add right  839c1c613856 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeSumPartialFourierUnfolding.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeSumPartialFourierUnfolding.lean#L32-L35

import Mathlib
import Definitions.hex_af.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColJoinColLColR
import Definitions.hex_7a.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSumInvariantUnipotentTranslate
import Definitions.hex_5e.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeSumPartialFourierUnfolding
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisUnfold GlobalTheory.CompanionTheory.EisUnfold.Period
variable {D : D7}

theorem P2M_GlobalTheory_CompanionTheory_EisUnfold_Period_inner_add_right__839c1c613856 (V : HSp D) {s : ℕ} (x y z : Mx D V.rank s) :
    (inner V x (y + z) : Mx D s s) = inner V x y + inner V x z := by sorry

alias «GlobalTheory».«CompanionTheory».«EisUnfold».«Period».«inner_add_right'» := P2M_GlobalTheory_CompanionTheory_EisUnfold_Period_inner_add_right__839c1c613856
