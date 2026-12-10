-- Prove2me | Theorems.hex_41.hex_f7.Thm_GlobalTheory_CompanionTheory_SwUnf_SmallCell_exists_scalar
-- name    : GlobalTheory.CompanionTheory.SwUnf.SmallCell.exists_scalar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T10:49:12.07806+00:00
-- url     : https://prove2.me/theorems/41f7c2d5-f5de-5b52-92e0-d1ced6d084e0
-- title:
--   Small Cell: exists scalar
-- statement:
--   The Small Cell construction uses the exists scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NondegenerateCharacterCellFactorization.lean#L184-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NondegenerateCharacterCellFactorization.lean#L184-L194

import Mathlib
import Definitions.hex_ed.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_CoefDataExists
import Definitions.hex_62.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCell
import Definitions.hex_16.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AdelicConjTransposeBlockMatrixTwoByTwoFin_a0f6f0cb8c23f92f
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_ca.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SummableCell
import Definitions.hex_dd.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCellsDecomposition
import Definitions.hex_f3.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinRationalPoints
import Definitions.hex_f1.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHalfTr
import Definitions.hex_a6.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NondegenerateCharacterCellFactorization
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_3d.Thm_GlobalTheory_FinWeilForm_exists_scalar
import Theorems.hex_89.hex_72.Thm_GlobalTheory_IdemModTwo_SplitAt_exists_scalar
import Theorems.hex_7c.hex_f8.Thm_GlobalTheory_LFun_HeckeScalar_exists_scalar
import Theorems.hex_ec.hex_a4.Thm_GlobalTheory_SplitCentral_exists_scalar
import Theorems.hex_16.hex_91.Thm_GlobalTheory_ThetaScalar_exists_scalar
import Theorems.hex_d9.hex_49.Thm_GlobalTheory_WeilUniq_exists_scalar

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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS GlobalTheory.Eis GlobalTheory.CompanionTheory.SwUnf
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwUnf GlobalTheory.CompanionTheory.SwUnf.SmallCell
open GlobalTheory.StdUnn.Model GlobalTheory.StdUnn.LeftInvSect
variable {D : D7} {n : ℕ}

theorem GlobalTheory.CompanionTheory.SwUnf.SmallCell.exists_scalar (x : AF D.host.F) :
    ∃ t : AF D.host.F, halfTr (algebraMap (AF D.host.F) (AE D) t * 2) = x := by sorry
