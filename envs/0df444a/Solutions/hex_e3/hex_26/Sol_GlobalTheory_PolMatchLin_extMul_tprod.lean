-- Prove2me | solution 1 for GlobalTheory.PolMatchLin.extMul_tprod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:57:57.069861+00:00
-- url     : https://prove2.me/submissions/2a3ff9ad-d4c6-46f5-9cb9-8bb929c4d7db

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_55.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolMatchLinearCombination
import Theorems.hex_e6.hex_32.Thm_GlobalTheory_PolMatchLin_extMul_apply
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
open GlobalTheory GlobalTheory.PolMatchLin
namespace GlobalTheory.PolMatchLin
theorem _root_.solution {ι : Type} (M : ι → Type) [∀ v, AddCommGroup (M v)] [∀ v, Module ℂ (M v)]
    (S T : Finset ι) (h : S ⊆ T) (z : ∀ v, M v) (u : ∀ v, M v) (hu : ∀ v ∈ T, v ∉ S → u v = z v) :
    PiTensorProduct.lift (extMul M S T h z) (PiTensorProduct.tprod ℂ fun v : S => u v) =
      PiTensorProduct.tprod ℂ fun v : T => u v := by
  classical
  rw [PiTensorProduct.lift.tprod, extMul_apply]
  congr 1
  funext v
  by_cases hv : (v : ι) ∈ S
  · rw [dif_pos hv]
  · rw [dif_neg hv, hu v v.2 hv]
end GlobalTheory.PolMatchLin
