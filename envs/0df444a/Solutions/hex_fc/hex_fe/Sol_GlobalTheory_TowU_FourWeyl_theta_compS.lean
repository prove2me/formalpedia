-- Prove2me | solution 1 for GlobalTheory.TowU.FourWeyl.theta_compS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:53:37.366709+00:00
-- url     : https://prove2.me/submissions/9a34cae3-8e8b-4178-9ff0-322b361d267b

import Mathlib
import Definitions.hex_8c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DblActId
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzWeylFourier
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzLeviInverseTranspose
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_e9.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFourierRealisesWeylElement
import Theorems.hex_e7.hex_0f.Thm_GlobalTheory_TowU_FourWeyl_sgn_mul_self
import Theorems.hex_f2.hex_a9.Thm_GlobalTheory_TowU_FourWeyl_sgnV_sgnV
import Theorems.hex_bb.hex_25.Thm_GlobalTheory_TowU_FourWeyl_compS_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_a2.hex_ff.Thm_GlobalTheory_MixedSignature_sgn_mul_self
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix Classical
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.TowU
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix
noncomputable section
open GlobalTheory GlobalTheory.TowU GlobalTheory.TowU.FourWeyl
open GlobalTheory.AdelicSvN.Weyl GlobalTheory.AdelicSvNLevi
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
omit [Fintype κ]
namespace GlobalTheory.TowU.FourWeyl
theorem _root_.solution (ε : κ → ℤˣ) (φ : (κ → AF F) → ℂ) : thetaSum F (compS F ε φ) = thetaSum F φ := by
  unfold thetaSum
  rw [← (Function.Involutive.toPerm (sgnV (R := F) ε) (sgnV_sgnV ε)).tsum_eq]
  refine tsum_congr fun ξ => ?_
  rw [compS_apply]
  congr 1
  funext i
  show ((ε i : ℤ) : AF F) * algebraMap F (AF F) (((ε i : ℤ) : F) * ξ i) = _
  rw [map_mul, map_intCast, ← mul_assoc, sgn_mul_self, one_mul]
end GlobalTheory.TowU.FourWeyl
