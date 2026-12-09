-- Prove2me | solution 1 for GlobalTheory.ThetaLevelF.finIdem_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T00:03:40.191385+00:00
-- url     : https://prove2.me/submissions/f8a05878-92ed-47e6-92bd-1b5e4df421ae

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatPairIff
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLintegralSqEqMulSetLIntegralThetaTransformStatement
import Definitions.hex_4d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformFixedBySmallFiniteHeisenberg
import Definitions.hex_d7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilTransportAdelicSchwartzCmExtension
import Definitions.hex_02.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformAdelicSchwartzHasFiniteLevelCM
import Theorems.hex_1c.hex_52.Thm_GlobalTheory_ThetaLevelF_infIdem_smul
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c9.hex_c2.Thm_GlobalTheory_ThetaLevel_infIdem_smul
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.ThetaLevelF
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThetaLevelF
theorem _root_.solution (z : AF F ⊗[F] E) (hz : infPartF F E z = 0) : pairA F 0 1 • z = z := by
  have h1 : pairA F 0 1 + pairA F 1 0 = 1 := Prod.ext (zero_add 1) (add_zero 1)
  have h2 := infIdem_smul z
  rw [show Algebra.TensorProduct.map (fstA F) (AlgHom.id F E) z = 0 from hz, map_zero] at h2
  calc pairA F 0 1 • z = pairA F 0 1 • z + pairA F 1 0 • z := by rw [h2, add_zero]
    _ = z := by rw [← add_smul, h1, one_smul]
end GlobalTheory.ThetaLevelF
