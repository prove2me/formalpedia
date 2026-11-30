-- Prove2me | solution 1 for GlobalTheory.cmAdele_dictionary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:59:26.797133+00:00
-- url     : https://prove2.me/submissions/f067ca70-fa7a-46cf-9515-28388a76db46

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_f8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsCmAdeleTensorEquivMixedFiniteStatement
import Definitions.hex_4c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CmExtensionAdelesStandardModelDictionary
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b1.hex_ee.Thm_GlobalTheory_T_exists_cm_adele_tensor_equiv_mixed_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain NumberField.mixedEmbedding Complex Classical HeckeCharacterZeroLocus.ThmBIn
open scoped TensorProduct ContDiff nonZeroDivisors
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∃ Φ : AE F E ≃+* (mixedSpace E × FiniteAdeleRing (𝓞 E) E), (∀ x : E, Φ (incA F E x) = (mixedEmbedding E x, algebraMap E _ x)) ∧ (∀ y, finPart F E y ∈ intAE F E ↔ ∀ P, Valued.v ((Φ y).2 P) ≤ 1) ∧ (∀ v ε, IsPlaceIdem F v ε → (Φ (algebraMap (AF F) (AE F E) ε)).1 = 0 ∧ ∀ P : HeightOneSpectrum (𝓞 E), (Φ (algebraMap (AF F) (AE F E) ε)).2 P = if P.under (𝓞 F) = v then 1 else 0) ∧ Continuous Φ.symm ∧ ∀ x : (mixedSpace E × FiniteAdeleRing (𝓞 E) E)ˣ, (x : (mixedSpace E × FiniteAdeleRing (𝓞 E) E)).2 = 1 → (∀ w, ((x : (mixedSpace E × FiniteAdeleRing (𝓞 E) E)).1.2 w).im = 0) → ∃ a : (AF F)ˣ, Φ (idF F E a : (AE F E)ˣ) = x := by
  intro F E _ _ _ _ _ σ h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨Φ, a1, a2, a3, a4, a5⟩ := GlobalTheory.T.exists_cm_adele_tensor_equiv_mixed_finite F E σ h1 h2 h3 h4
  refine ⟨Φ, a1, a2, ?_, a4, a5⟩
  rintro v ε ⟨α, rfl, hv, hv'⟩
  exact a3 v (pairA F 0 α) rfl hv hv'
end GlobalTheory
