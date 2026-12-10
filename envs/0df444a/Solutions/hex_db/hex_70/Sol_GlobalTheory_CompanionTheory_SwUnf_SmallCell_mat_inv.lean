-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SwUnf.SmallCell.mat_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T12:50:31.10058+00:00
-- url     : https://prove2.me/submissions/1fe493ba-1250-4aa6-9fac-7c70e279f320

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
import Theorems.hex_42.hex_4b.Thm_GlobalTheory_CompanionTheory_SwUnf_SmallCell_inv_blocks
import Theorems.hex_cb.hex_d8.Thm_GlobalTheory_CompanionTheory_SwUnf_SmallCell_unitary_rel
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Mem_VolExists_mat_mul
import Theorems.hex_2c.hex_57.Thm_GlobalTheory_Mem_VolExists_mat_one
import Theorems.hex_41.hex_ed.Thm_GlobalTheory_StdUnn_Frame_block_matrix_one
import Theorems.hex_ff.hex_49.Thm_GlobalTheory_StdUnn_Frame_submatrix_fromBlocks_mul
import Theorems.hex_e7.hex_ba.Thm_GlobalTheory_StdUnn_LeftInvSect_mat_mul
import Theorems.hex_89.hex_4a.Thm_GlobalTheory_StdUnn_LeftInvSect_mat_one
import Theorems.hex_c4.hex_9f.Thm_GlobalTheory_StdUnn_Model_block_matrix_one
import Theorems.hex_56.hex_51.Thm_GlobalTheory_StdUnn_Model_submatrix_fromBlocks_mul
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_VolPairExists_mat_mul
import Theorems.hex_34.hex_e4.Thm_GlobalTheory_VolPairExists_mat_one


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
namespace GlobalTheory.CompanionTheory.SwUnf.SmallCell
theorem _root_.solution (g : G D n) {A B C E' : Mx D n n} (hg : mat g = blk4 A B C E') :
    mat g⁻¹ = blk4 (adj E') (-adj B) (-adj C) (adj A) := by
  obtain ⟨h1, h2, h3, h4⟩ := unitary_rel g hg
  obtain ⟨e1, e2, e3, e4⟩ := inv_blocks A B C E' (adj A) (adj B) (adj C) (adj E') h1 h2 h3 h4
  have hN : blk4 (adj E') (-adj B) (-adj C) (adj A) * mat g = 1 := by
    rw [hg, submatrix_fromBlocks_mul, e1, e2, e3, e4, block_matrix_one]
  have hm : mat g * mat g⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel, mat_one]
  calc mat g⁻¹ = (blk4 (adj E') (-adj B) (-adj C) (adj A) * mat g) * mat g⁻¹ := by rw [hN, one_mul]
    _ = _ := by rw [mul_assoc, hm, mul_one]
end GlobalTheory.CompanionTheory.SwUnf.SmallCell
