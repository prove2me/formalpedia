-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisCovar.FieldGenPf.exists_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:20:20.32815+00:00
-- url     : https://prove2.me/submissions/393cd7e9-1c4f-4e54-8996-8a82591c72d8

import Mathlib
import Definitions.hex_98.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMatrixMul
import Definitions.hex_9d.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBlockMatrixTwoByTwoFinEq
import Definitions.hex_0d.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ComplementSubspace
import Definitions.hex_ab.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatImpliesFieldGeneration
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_c3.hex_23.Thm_GlobalTheory_AutFunCounterexample_cT_cT
import Theorems.hex_0b.hex_f0.Thm_GlobalTheory_CompanionTheory_BruhatCell_blockMatrixTwoByTwoFin_injective
import Theorems.hex_3c.hex_49.Thm_GlobalTheory_CompanionTheory_BruhatCell_cT_blk4
import Theorems.hex_60.hex_1a.Thm_GlobalTheory_CompanionTheory_BruhatCell_cT_cT
import Theorems.hex_fb.hex_02.Thm_GlobalTheory_CompanionTheory_BruhatCell_cT_eId
import Theorems.hex_3d.hex_0e.Thm_GlobalTheory_CompanionTheory_BruhatCell_cT_extB
import Theorems.hex_de.hex_33.Thm_GlobalTheory_CompanionTheory_BruhatCell_cT_inv
import Theorems.hex_32.hex_42.Thm_GlobalTheory_CompanionTheory_BruhatCell_cT_mul
import Theorems.hex_f4.hex_9d.Thm_GlobalTheory_CompanionTheory_BruhatCell_cT_neg
import Theorems.hex_02.hex_a1.Thm_GlobalTheory_CompanionTheory_BruhatCell_cT_one
import Theorems.hex_d3.hex_4f.Thm_GlobalTheory_CompanionTheory_BruhatCell_cT_zero
import Theorems.hex_a7.hex_9e.Thm_GlobalTheory_CompanionTheory_BruhatCell_eId_mul_eId
import Theorems.hex_be.hex_41.Thm_GlobalTheory_CompanionTheory_BruhatCell_exists_blockMatrixTwoByTwoFin_eq
import Theorems.hex_9c.hex_f4.Thm_GlobalTheory_CompanionTheory_BruhatCell_isUnit_det_cT
import Theorems.hex_ad.hex_d6.Thm_GlobalTheory_CompanionTheory_BruhatCell_is_siegel_parabolic_block_iff
import Theorems.hex_94.hex_e2.Thm_GlobalTheory_CompanionTheory_BruhatCell_unitary_mul
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_OrbitGrowth_main
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
import Theorems.hex_9b.hex_35.Thm_GlobalTheory_SmoothForms_Bracket_unitary_mul
import Theorems.hex_24.hex_34.Thm_GlobalTheory_SmoothForms_SecondKind_main
import Theorems.hex_55.hex_a3.Thm_P2M_GlobalTheory_ExistsNatMulIsIntegral__main_38cfb947c5e1
import Theorems.hex_a2.hex_41.Thm_UpperTheory_Reformulated_B_ComplementSubspace_main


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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisCovar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisCovar GlobalTheory.CompanionTheory.EisCovar.FieldGenPf
open GlobalTheory.CompanionTheory.BruhatCell (cT_mul cT_one cT_zero cT_neg cT_cT isUnit_det_cT cT_inv cT_blk4 cT_eId cT_extB
  eId_mul_eId exists_blockMatrixTwoByTwoFin_eq is_siegel_parabolic_block_iff unitary_mul blockMatrixTwoByTwoFin_injective)
variable {K : Type} [Field K]
namespace GlobalTheory.CompanionTheory.EisCovar.FieldGenPf
theorem _root_.solution {n : ℕ} (U : Submodule K (Fin n → K)) :
    ∃ (c : Matrix (Fin (Module.finrank K U)) (Fin n) K) (a : Matrix (Fin n) (Fin n) K),
      (LinearIndependent K c ∧ Submodule.span K (Set.range c) = U) ∧ IsCompl c a :=
  _root_.UpperTheory.Reformulated.B.ComplementSubspace.main U
end GlobalTheory.CompanionTheory.EisCovar.FieldGenPf
