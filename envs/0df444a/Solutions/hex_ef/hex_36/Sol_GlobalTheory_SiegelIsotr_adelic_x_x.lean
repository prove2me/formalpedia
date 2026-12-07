-- Prove2me | solution 1 for GlobalTheory.SiegelIsotr.adelic_x_x
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:01:19.236283+00:00
-- url     : https://prove2.me/submissions/9ae55f4d-f110-4b47-ba5f-2bf75437784f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_84.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulIncMLagP
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedMatrixPhaseIdentity
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_SiegelIsotr_adapted_x_x
import Theorems.hex_9c.hex_79.Thm_GlobalTheory_SiegelIsotr_incM_map_cA
import Theorems.hex_cf.hex_42.Thm_GlobalTheory_SiegelIsotr_incM_mul
import Theorems.hex_81.hex_bb.Thm_GlobalTheory_SiegelIsotr_incM_transpose
import Theorems.hex_9e.hex_75.Thm_GlobalTheory_SiegelIsotr_col_incV
import Theorems.hex_e3.hex_da.Thm_GlobalTheory_SiegelIsotr_incM_zero
import Theorems.hex_4b.hex_fa.Thm_GlobalTheory_SiegelIsotr_col_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_c4.hex_1e.Thm_GlobalTheory_OddRank_col
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.SiegelIsotr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁} {i₀ i₁ : ℕ}
namespace GlobalTheory.SiegelIsotr
theorem _root_.solution (h : H'.IsAdapted σ B W W₁ i₀ i₁) :
    (col (incV F H'.x))ᵀ * incM F W.J * (col (incV F H'.x)).map (cA σ) = 0 := by
  rw [col_incV, incM_map_cA, col_map, incM_transpose, incM_mul, incM_mul, adapted_x_x h, incM_zero]
end GlobalTheory.SiegelIsotr
