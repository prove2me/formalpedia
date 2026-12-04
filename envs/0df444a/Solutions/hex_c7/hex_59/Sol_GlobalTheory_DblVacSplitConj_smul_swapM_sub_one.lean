-- Prove2me | solution 1 for GlobalTheory.DblVacSplitConj.smul_swapM_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:30:08.175147+00:00
-- url     : https://prove2.me/submissions/cc62bc29-a75c-4a25-95f0-55bfa582b293

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagOneNegOneConjAntidiagonalStabilizerMem
import Definitions.hex_9c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagMemDoubledVacuumLatticeStabilizer
import Definitions.hex_c7.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLatticeDoubleVector
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.DblVacSplitConj
open GlobalTheory.DblVac Matrix
local notation:70 A:70 " ⬝ₘ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B
variable {A : Type} [CommRing A] {d : ℕ}
namespace GlobalTheory.DblVacSplitConj
theorem _root_.solution {a b u : A} (hua : u * a = 0) (hub : u * b = 0) : u • (swapM d a b - 1) = 0 := by
  rw [swapM, ← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_smul, ← fromBlocks_zero]
  congr 1
  · module
  · linear_combination (norm := module) (-hub) • (1 : Matrix (Fin d) (Fin d) A)
  · linear_combination (norm := module) hua • (1 : Matrix (Fin d) (Fin d) A)
  · linear_combination (norm := module) (-2 * hua - 2 * hub) • (1 : Matrix (Fin d) (Fin d) A)
end GlobalTheory.DblVacSplitConj
