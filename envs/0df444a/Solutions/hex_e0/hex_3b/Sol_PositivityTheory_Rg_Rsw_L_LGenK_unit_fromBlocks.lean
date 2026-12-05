-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LGenK.unit_fromBlocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:46:38.223616+00:00
-- url     : https://prove2.me/submissions/b6623388-cdc2-45aa-98e3-8d344100f689

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_ee.hex_48.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGenKD
import Definitions.hex_f1.hex_1e.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGenKE
import Theorems.hex_5d.hex_e8.Thm_PositivityTheory_Rg_Rsw_L_LGenK_submatrix_fromBlocks_mul
import Theorems.hex_9d.hex_45.Thm_PositivityTheory_Rg_Rsw_L_LGenK_conj_block_matrix
import Theorems.hex_42.hex_05.Thm_PositivityTheory_Rg_Rsw_L_LGenK_blockMatrixTwoByTwoFin_injective
import Theorems.hex_ee.hex_a8.Thm_PositivityTheory_Rg_Rsw_L_LGenK_cj_fromBlocks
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
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LGenK
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}
namespace PositivityTheory.Rg.Rsw.L.LGenK
theorem _root_.solution (s : R →+* R) (a b c d : Matrix (Fin n) (Fin n) R)
    (h : cj s (blk4 a b c d) * blk4 0 1 (-1) 0 * blk4 a b c d = blk4 0 1 (-1) 0) :
    cj s (fromBlocks a b c d) * fromBlocks 0 1 (-1) 0 * fromBlocks a b c d = fromBlocks 0 1 (-1) 0 := by
  rw [conj_block_matrix, submatrix_fromBlocks_mul, submatrix_fromBlocks_mul] at h
  obtain ⟨h1, h2, h3, h4⟩ := blockMatrixTwoByTwoFin_injective h
  rw [cj_fromBlocks, fromBlocks_multiply, fromBlocks_multiply, h1, h2, h3, h4]
end PositivityTheory.Rg.Rsw.L.LGenK
