-- Prove2me | solution 1 for GlobalTheory.DblVacGauss.nbU_mem_PAnti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:54:17.765127+00:00
-- url     : https://prove2.me/submissions/b863dc2b-5618-4972-9119-1c622f9cb063

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockOfMatrix
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMul
import Definitions.hex_3b.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumStabilizerGaussDecompositionBigCell
import Theorems.hex_10.hex_aa.Thm_P2M_GlobalTheory_DblVacGauss_fromBlocks_mul_fromRows__b105657aa7f2
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open GlobalTheory GlobalTheory.DblVacGauss
open GlobalTheory.DblVac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {σ : E →ₐ[F] E} {d : ℕ} {W : Spc F E d} {v : Pl F}
namespace GlobalTheory.DblVacGauss
theorem _root_.solution (Z : Matrix (Fin d) (Fin d) (AE F E))
    (hZ : Zᵀ * incM F W.J + incM F W.J * Z.map (cA σ) = 0) : nbU σ W Z hZ ∈ PAnti σ W := by
  refine ⟨1, ?_⟩
  have e : nb Z * (Matrix.fromRows 1 (-1) : Matrix (Fin d ⊕ Fin d) (Fin d) (AE F E)) =
      (Matrix.fromRows 1 (-1) : Matrix (Fin d ⊕ Fin d) (Fin d) (AE F E)) * (1 : Matrix (Fin d) (Fin d) (AE F E)) := by
    rw [Matrix.mul_one, nb, fromBlocks_mul_fromRows']
    congr 1 <;> noncomm_ring
  exact e
end GlobalTheory.DblVacGauss
