-- Prove2me | solution 1 for GlobalTheory.T.haar_skew_scaling_idele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:40:11.750307+00:00
-- url     : https://prove2.me/submissions/af3e3c31-8562-4f5f-ab82-4b3860c8ea9f

import Mathlib
import Definitions.hex_08.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarSkewScalingIdele
import Mathlib
import Definitions.hex_5e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabAtPair
import Definitions.hex_d7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarSkewScalingIdeleStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_8a.hex_ac.Thm_GlobalTheory_ThK_LemF_QuotInv_map_normSmul_inv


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.QuotInv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (hσ : ∀ e, σ (σ e) = e) (v : Pl F) (t : (AE F E)ˣ), t ∈ idelesAt E (evFin F v) →
    ∀ ν : Measure (skewAt σ (evFin F v)), ν.IsAddHaarMeasure →
      ν.map (normSmul hσ (t⁻¹ : (AE F E)ˣ).1) = absE F E t • ν := by
  first | exact @GlobalTheory.ThK.LemF.QuotInv.map_normSmul_inv | exact GlobalTheory.ThK.LemF.QuotInv.map_normSmul_inv | (intros; apply GlobalTheory.ThK.LemF.QuotInv.map_normSmul_inv <;> assumption)
end _root_.GlobalTheory.T
