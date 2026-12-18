-- Prove2me | solution 1 for GlobalTheory.IndLine.indLineInf_beta_of_isMatched
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T03:18:37.626805+00:00
-- url     : https://prove2.me/submissions/0e26cb29-cef8-4668-add3-a380f5d38abe

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_d5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaIntegrabilityStatement
import Definitions.hex_02.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLineLeviEigenvalueStatement
import Definitions.hex_b3.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaUnfoldingStatement
import Definitions.hex_2a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaNonvanishingStatement
import Definitions.hex_0b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigBFinite
import Theorems.hex_30.hex_32.Thm_GlobalTheory_IndLine_eq_zero_of_pGen
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e8.hex_d7.Thm_GlobalTheory_T_config_b_theta_integrability
import Theorems.hex_9c.hex_d7.Thm_GlobalTheory_T_config_b_theta_nonvanishing
import Theorems.hex_10.hex_66.Thm_GlobalTheory_T_config_b_theta_unfolding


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
noncomputable section
open GlobalTheory GlobalTheory.IndLine
namespace GlobalTheory.IndLine
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b)
    (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a (b + 2)) (Rf : FinMaps F a (b + 2))
      (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W) (R₁ : RealMaps F a b) (Rf₁ : FinMaps F a b),
      IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
      IndLineInf B G.M G₁.M om om₁ R.p R₁.p H' X.β ((a : ℝ) / 2) := by
  intro hKP F E _ _ _ _ _ σ B a b G G₁ H H' hC X om om' R Rf om₁ om₁' R₁ Rf₁ hM hM₁ φ φ' hφ hφ'
  obtain ⟨V, hV0, hVK, hV⟩ := GlobalTheory.T.config_b_theta_nonvanishing hKP F E σ B a b G G₁ H H' hC X om om' R Rf om₁ om₁' R₁ Rf₁ hM hM₁
  have hG := GlobalTheory.T.config_b_theta_unfolding hKP F E σ B a b G G₁ H H' hC X om om' R Rf om₁ om₁' R₁ Rf₁ hM hM₁ V hV0 hVK
  have hX : IsHecke F E X.β := hM.triple.chars.heckeβ
  rcases hV φ φ' hφ hφ' with h0 | ⟨c, hc⟩
  · exact Or.inl (eq_zero_of_pGen hC hX hφ hG h0)
  · refine Or.inr ⟨c, ?_⟩
    have e := eq_zero_of_pGen hC hX
      (GlobalTheory.T.config_b_theta_integrability hKP F E σ B a b G G₁ H H' hC X om om' R Rf om₁ om₁' R₁ Rf₁ hM hM₁ φ φ' hφ hφ' c) hG
      (fun v hv => by rw [LinearMap.sub_apply, LinearMap.smul_apply, hc v hv, sub_self])
    exact sub_eq_zero.1 e
end GlobalTheory.IndLine
