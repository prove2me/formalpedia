-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.LocLawH.mat_nOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:26:07.050215+00:00
-- url     : https://prove2.me/submissions/698c31e6-dc79-477b-8c75-095709ec5083

import Definitions.hex_32.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocLawC
import Definitions.hex_52.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocLawD
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_17.hex_6e.Thm_GlobalTheory_WeilVacMove_compAt_one
import Theorems.hex_6f.hex_aa.Thm_PositivityTheory_Rg_Sw_Glob_LocLawH_block_matrix_diagonal_one_eq_one
import Theorems.hex_28.hex_37.Thm_PositivityTheory_Rg_Sw_Glob_LocLawH_compAt_atT
import Theorems.hex_2c.hex_0f.Thm_PositivityTheory_Rg_Sw_Glob_LocLawH_compAt_atT_ne
import Theorems.hex_50.hex_6e.Thm_PositivityTheory_Rg_Sw_Glob_LocLawH_compAt_zero
import Theorems.hex_4d.hex_c7.Thm_PositivityTheory_Rg_Sw_Glob_LocLawH_component_block_matrix
import Theorems.hex_b7.hex_e3.Thm_PositivityTheory_Rg_Sw_Glob_LocLawH_finPart_atT_map
import Theorems.hex_e4.hex_6c.Thm_PositivityTheory_Rg_Sw_Glob_LocLawH_finite_part_block_matrix_map
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.LocLawH
variable {D : D7} {n : ℕ}
namespace PositivityTheory.Rg.Sw.Glob.LocLawH
theorem _root_.solution {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D} (hσ : GlobalTheory.FockCompare.Chart θ σ) {τ : D.what₂.Tau}
    {ι : PositivityTheory.Rg.Sw.GR n →* G D n} (hι : IsPlaceEmb θ τ ι) (y : PositivityTheory.Rg.Sw.GR n) (b : Matrix (Fin n) (Fin n) ℂ)
    (hy : mR y = Matrix.fromBlocks 1 b 0 1) : mat (ι y) = blk4 1 (atT σ τ b) 0 1 := by
  refine ext_mx hσ ?_ ?_
  · rw [(hι.2 y).2.2, finite_part_block_matrix_map, finPart_atT_map hσ τ b, Matrix.map_zero _ (map_zero _),
      Matrix.map_one _ (map_zero _) (map_one _), block_matrix_diagonal_one_eq_one]
  · intro τ'
    by_cases e : τ' = τ
    · rw [e, (hι.2 y).1, hy, component_block_matrix (R := ℂ), compAt_one, compAt_atT hσ, compAt_zero]
      rfl
    · rw [(hι.2 y).2.1 τ' e, component_block_matrix (R := ℂ), compAt_one, compAt_atT_ne hσ e, compAt_zero, block_matrix_diagonal_one_eq_one]
end PositivityTheory.Rg.Sw.Glob.LocLawH
