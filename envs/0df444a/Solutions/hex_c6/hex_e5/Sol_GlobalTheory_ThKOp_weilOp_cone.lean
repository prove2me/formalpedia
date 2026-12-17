-- Prove2me | solution 1 for GlobalTheory.ThKOp.weilOp_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:05:18.155839+00:00
-- url     : https://prove2.me/submissions/aa626c16-8308-4a74-8cfa-322149a14e2f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ee.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfMemSchA
import Definitions.hex_76.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerIntegralUnfoldStatement
import Definitions.hex_9f.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerIntegralFiniteStatement
import Definitions.hex_d5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerIntegralConvergesStatement
import Definitions.hex_e4.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOpCone
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_a3.hex_e3.Thm_GlobalTheory_T_config_a_stabilizer_integral_converges
import Theorems.hex_6a.hex_06.Thm_GlobalTheory_T_config_a_stabilizer_integral_finite
import Theorems.hex_64.hex_e0.Thm_GlobalTheory_T_config_a_stabilizer_integral_unfold
import Theorems.hex_97.hex_63.Thm_GlobalTheory_ThKOp_continuous_of_mem_schA
import Theorems.hex_10.hex_8f.Thm_GlobalTheory_ThetaTransformMeas_continuous_of_mem_schA
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_WeilM_IsUWeilPair_isUSplitting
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThKOp
namespace GlobalTheory.ThKOp
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' → ∀ (K : Subgroup (UA σ G.V.J)) (μK : Measure K) (μ : Measure (AE F E)ˣ), IsStab B K → μK.IsHaarMeasure → μ.IsHaarMeasure → ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e → ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W), IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ Ψ ∈ schA F (Fin (b + 2) × Fin (b + 2 + a')), ∀ x : UA σ G₁.V.J × UA σ G₁.W.J,
      om₁ x (cone B G.M om e K μK μ (shiftA H H') X.ν ((b + 2 - a') / 2) Ψ) =
        fun y => ∫ k, ∫ l, om₁ x (e (G.M.co.rho B.ψ (shiftA H H' l) (om (k.1, 1) Ψ))) y * (X.ν l : ℂ) *
          ((absE F E l : ℝ) : ℂ) ^ ((b + 2 - a') / 2) ∂μ ∂μK := by
  intro hKP F E _ _ _ _ _ σ B b a' G G₁ H H' hC K μK μ hK hμK hμ e he X om om' om₁ om₁' hT hT₁ Ψ hΨ x
  have hA := GlobalTheory.T.config_a_stabilizer_integral_unfold hKP F E σ B b a' G G₁ H H' hC K μK μ hK hμK hμ e he X om om' om₁ om₁' hT hT₁ Ψ hΨ
  have hpres := (IsUWeilPair.isUSplitting hT₁.weil).pres x _ hA
  have hL : Continuous (om₁ x (cone B G.M om e K μK μ (shiftA H H') X.ν ((b + 2 - a') / 2) Ψ)) :=
    continuous_of_mem_schA hpres
  have hR := GlobalTheory.T.config_a_stabilizer_integral_finite hKP F E σ B b a' G G₁ H H' hC K μK μ hK hμK hμ e he X om om' om₁ om₁' hT hT₁ Ψ hΨ x
  letI : MeasurableSpace (Fin b × Fin (b + a') → AF F) := borel _
  haveI : BorelSpace (Fin b × Fin (b + a') → AF F) := ⟨rfl⟩
  have hE := GlobalTheory.T.config_a_stabilizer_integral_converges hKP F E σ B b a' G G₁ H H' hC K μK μ hK hμK hμ e he X om om' om₁ om₁' hT hT₁ Ψ hΨ x
    Measure.addHaar inferInstance
  exact (Continuous.ae_eq_iff_eq Measure.addHaar hL hR).1 hE
end GlobalTheory.ThKOp
