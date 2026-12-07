-- Prove2me | solution 1 for GlobalTheory.FockBridge.FramesAlpha.frames_alpha
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:03:20.026968+00:00
-- url     : https://prove2.me/submissions/a066434a-9131-4b7b-8f86-d22d6cd79a0b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExists
import Definitions.hex_ad.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedRealFrameExistsStatement
import Definitions.hex_97.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationAGlobalIdentity
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_31.hex_56.Thm_GlobalTheory_LeviKInf_incM_map_piInf
import Theorems.hex_23.hex_7a.Thm_GlobalTheory_RealLift_Main_incM_map_piInf
import Theorems.hex_82.hex_81.Thm_GlobalTheory_RealLift_frameEx_holds
import Theorems.hex_c6.hex_f4.Thm_GlobalTheory_T_adapted_real_frame_exists
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory.FockBridge
open scoped Classical
open GlobalTheory GlobalTheory.FockBridge GlobalTheory.FockBridge.FramesAlpha
namespace GlobalTheory.FockBridge.FramesAlpha
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b)
    (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F (b + 2) a') (Rf : FinMaps F (b + 2) a')
      (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W) (R₁ : RealMaps F b a') (Rf₁ : FinMaps F b a'),
      IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
      ∃ (A : InfinitePlace F → Matrix (Fin (b + 2)) (Formalism.BasicNotions.TH.Ix (b + 2 - G.p) G.p) ℂ) (C : InfinitePlace F → Matrix (Fin (b + 2 + a')) (Formalism.BasicNotions.TH.Ix (b + 2 + a' - (G.p + G.q)) (G.p + G.q)) ℂ) (r₀ : Fin (b + 2 + a' - (G.p + G.q))) (s₀ : Fin (G.p + G.q)), IsFrames B G.V G.W A C ∧ IsAdaptedFrame B H' C r₀ s₀ := by
  intro _ F E _ _ _ _ _ σ B b a' G G₁ H H' hCfg X om om' R Rf om₁ om₁' R₁ Rf₁ hM hM₁
  have hB := hM.triple.base
  have hg := hM.triple.geo
  have hg₁ := hM₁.triple.geo
  have hq := hCfg.q0
  have hq₁ := hCfg.q1
  have hp := hCfg.ep
  have ha := hg₁.aBig
  obtain ⟨r₀, s₀, C, hC, hCθ, hAd⟩ := GlobalTheory.T.adapted_real_frame_exists F E σ B (b + 2 + a') (b + a') 0 (b + 1)
    (b + 2 + a' - (G.p + G.q)) (G.p + G.q) (b + a' - (G₁.p + G₁.q)) (G₁.p + G₁.q) G.W G₁.W H' hB hg.hW hg₁.hW hCfg.hH'
    (by omega) (by omega)
  choose A hA hAθ using fun w => GlobalTheory.RealLift.frameEx_holds _ _ _ _ _ (hg.hV.sig w) (hg.hV.cartan w)
  refine ⟨A, C, r₀, s₀, ⟨⟨one_mul _, fun w => ?_, hC⟩, hAθ, hCθ⟩, hAd⟩
  rw [GlobalTheory.RealLift.Main.incM_map_piInf, one_smul]
  exact hA w
end GlobalTheory.FockBridge.FramesAlpha
