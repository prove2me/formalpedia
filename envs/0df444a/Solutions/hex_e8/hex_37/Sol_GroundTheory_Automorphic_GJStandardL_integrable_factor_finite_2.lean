-- Prove2me | solution 2 for GroundTheory.Automorphic.GJStandardL.integrable_factor_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:46:36.633324+00:00
-- url     : https://prove2.me/submissions/be48f6a4-01a0-4fcd-809d-06c05a30797c

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump
import Definitions.hex_fd.hex_a4.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEuler
import Theorems.hex_3b.hex_e3.Thm_GroundTheory_Automorphic_GJStandardL_integrable_finHaar_iff
import Theorems.hex_c0.hex_66.Thm_GroundTheory_Automorphic_GJStandardL_localHaar_integralGL
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_a6.hex_66.Thm_GroundTheory_Automorphic_RestrictedHaar_integrable_factor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJStandardL
theorem _root_.solution (F : ∀ v : HeightOneSpectrum (𝓞 K), GL (Fin n) (v.adicCompletion K) → ℂ)
    (hF : ∀ v, Measurable (F v))
    (hF1 : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ k ∈ integralGL (v.adicCompletion K) n, F v k = 1)
    {B : AdelicGLn.FiniteAdelicGL K n → ℂ}
    (hB : ∀ y, B y = ∏ᶠ v, F v (AdelicGLn.finiteRestrictedEquiv K n y v))
    (hint : Integrable B Measure.haar)
    (hne : ∀ v : HeightOneSpectrum (𝓞 K), (¬ ∀ k ∈ integralGL (v.adicCompletion K) n, F v k = 1) → ∫⁻ h, ‖F v h‖ₑ ∂localHaar n v ≠ 0)
    (v : HeightOneSpectrum (𝓞 K)) : Integrable (F v) (localHaar n v) := by
  have hν1 : ∀ v : HeightOneSpectrum (𝓞 K), localHaar n v
      (integralGL (v.adicCompletion K) n : Set (GL (Fin n) (v.adicCompletion K))) = 1 :=
    fun v ↦ localHaar_integralGL v
  exact RestrictedHaar.integrable_factor (G := fun v : HeightOneSpectrum (𝓞 K) ↦ GL (Fin n) (v.adicCompletion K))
    (fun v ↦ integralGL (v.adicCompletion K) n)
    (fun v ↦ isOpen_integralGL _ n) (fun v ↦ isCompact_integralGL _ n) (finHaar K n)
    (fun v ↦ localHaar n v) hν1 F hF hF1 (fun x ↦ ∏ᶠ v, F v (x v)) (fun x ↦ rfl)
    ((integrable_finHaar_iff _ hB).1 hint) hne v
end GroundTheory.Automorphic.GJStandardL
