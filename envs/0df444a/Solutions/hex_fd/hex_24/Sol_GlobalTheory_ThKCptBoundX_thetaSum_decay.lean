-- Prove2me | solution 1 for GlobalTheory.ThKCptBoundX.thetaSum_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:06:13.061337+00:00
-- url     : https://prove2.me/submissions/c4960d06-5e52-4c7c-b0cd-f5c797d4328c

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapIntertwines
import Definitions.hex_45.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFiniteApproximation
import Definitions.hex_4e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerFixesScaledLattice
import Definitions.hex_6d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualUniformDenominator
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfHasSig
import Definitions.hex_59.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormMixedEmbeddingNatMulLe
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedFormEqAdelicThetaDistribution
import Definitions.hex_ef.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatible
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_dc.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentTenth
import Theorems.hex_4d.hex_1e.Thm_GlobalTheory_ThKCptBoundX_arch_decay
import Theorems.hex_c9.hex_a9.Thm_GlobalTheory_FinPartHeis_finPart_right
import Theorems.hex_64.hex_97.Thm_GlobalTheory_XTermDecay_arch_decay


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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ThKCptBoundX
namespace GlobalTheory.ThKCptBoundX
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d₁ : ℕ) (X : Spc F E n) (W₁ : Spc F E d₁) (M₁ : Model σ X W₁), M₁.IsGood B.ψ →
    ∀ (n₁ : ℕ) (X₁ : Spc F E n₁) (H : Plane E n n₁) (M₂ : Model σ X₁ W₁), form σ X.J H.x H.y = 1 → M₂.IsGood B.ψ →
    ∀ e' : Fn F n d₁ →ₗ[ℂ] Fn F n₁ d₁, IsEv B M₁ M₂ H.ι 1 {u | ∃ z, u = Matrix.vecMulVec (incV F H.x) z} e' → B.IsGood σ →
    (∃ r s r' s' : ℕ, X.IsHerm σ B r s ∧ W₁.IsSkew σ B r' s') →
    ∀ φ ∈ schA F (Fin n × Fin d₁), ∀ N K : ℕ, 1 ≤ N → ∃ C : ℝ, ∀ w : Fin d₁ → E, (∀ i, ∃ o : 𝓞 E, (N : E) * w i = o) →
      ‖thetaSum F (e' (M₁.co.rho B.ψ (Matrix.vecMulVec (incV F H.y) (incV F w)) φ))‖ *
        (1 + ∑ i, ∑ v : InfinitePlace E, v (w i)) ^ K ≤ C := by
  intro F E _ _ _ _ _ σ B n d₁ X W₁ M₁ hM₁ n₁ X₁ H M₂ hH hM₂ e' hev hB hsig φ hφ N K hN
  obtain ⟨S, hSf, hSs, hS⟩ := GlobalTheory.FinPartHeis.finPart_right F E σ B n d₁ X W₁ M₁ H.y hB hM₁ φ hφ N hN
  have hC : ∀ Φ, Φ ∈ S → ∃ C : ℝ, ∀ w : Fin d₁ → E, (∀ i, ∃ o : 𝓞 E, (N : E) * w i = o) →
      ‖thetaSum F (e' (M₁.co.rho B.ψ (realAd F 1 • Matrix.vecMulVec (incV F H.y) (incV F w)) Φ))‖ *
        (1 + ∑ i, ∑ v : InfinitePlace E, v (w i)) ^ K ≤ C := fun Φ hΦ =>
    arch_decay F E σ B n d₁ X W₁ M₁ hM₁ n₁ X₁ H M₂ hH hM₂ e' hev hB hsig Φ (hSs hΦ) N K hN
  choose! C hC using hC
  refine ⟨∑ Φ ∈ hSf.toFinset, max (C Φ) 0, fun w hw => ?_⟩
  obtain ⟨Φ, hΦS, hΦe⟩ := hS w hw
  rw [hΦe]
  calc _ ≤ C Φ := hC Φ hΦS w hw
    _ ≤ max (C Φ) 0 := le_max_left _ _
    _ ≤ _ := Finset.single_le_sum (f := fun Φ => max (C Φ) 0) (fun _ _ => le_max_right _ _) (hSf.mem_toFinset.2 hΦS)
end GlobalTheory.ThKCptBoundX
