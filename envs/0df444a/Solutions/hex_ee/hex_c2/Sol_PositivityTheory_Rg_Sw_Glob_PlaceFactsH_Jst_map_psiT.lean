-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.PlaceFactsH.Jst_map_psiT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:15:07.800885+00:00
-- url     : https://prove2.me/submissions/620fe22b-6d3a-4623-a257-085e60d34147

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_FourierZeroN
import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_a8.hex_82.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_PlaceFacts
import Theorems.hex_26.hex_c0.Thm_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_block_matrix_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC Formalism.MainNotions.StandardLattice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
variable {D : D7} {n : ℕ}
open PositivityTheory.Rg.Sw.Glob.PlaceFactsH
namespace PositivityTheory.Rg.Sw.Glob.PlaceFactsH
theorem _root_.solution (τ : D.what₂.Tau) :
    (JR (AF D.host.F) (Jst D n)).map (Formalism.IndefR.Eqv.psiT D τ) = blk4 0 1 (-1) 0 := by
  change ((GlobalTheory.StdUnn.blk4 (0 : Matrix (Fin n) (Fin n) D.host.E) 1 (-1) 0).map
    (inclR (AF D.host.F))).map (Formalism.IndefR.Eqv.psiT D τ) = _
  rw [block_matrix_map, Matrix.map_neg _ (map_neg _), Matrix.map_zero _ (map_zero _),
    Matrix.map_one _ (map_zero _) (map_one _), block_matrix_map, Matrix.map_neg _ (map_neg _),
    Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _)]
end PositivityTheory.Rg.Sw.Glob.PlaceFactsH
