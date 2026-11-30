-- Prove2me | solution 1 for GlobalTheory.WittIntegral.ae_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:55:02.73713+00:00
-- url     : https://prove2.me/submissions/892e4874-6691-40c0-954d-90ab88caf62e

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ca.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorProperties
import Definitions.hex_ac.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DisjointSpanPerpLat
import Definitions.hex_89.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralWittTheoremAlmostAllPlaces
import Theorems.hex_de.hex_3b.Thm_GlobalTheory_WittIntegral_ae_mem
import Theorems.hex_e0.hex_8e.Thm_GlobalTheory_WittIntegral_repr_algebraMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.WittIntegral
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {d : ℕ} (b : Module.Basis (Fin d) F E)
namespace GlobalTheory.WittIntegral
theorem _root_.solution : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, ∀ a : Fv F v,
    algebraMap (Fv F v) (Fv F v ⊗[F] E) a ∈ intV b v ↔ a ∈ v.adicCompletionIntegers F := by
  obtain ⟨k, hk⟩ : ∃ k, b.repr 1 k ≠ 0 := by
    by_contra hne
    push Not at hne
    exact one_ne_zero (b.repr.map_eq_zero_iff.1 (Finsupp.ext hne))
  filter_upwards [Filter.eventually_all.2 fun k => ae_mem (b.repr 1 k), ae_mem (b.repr 1 k)⁻¹] with v h1 h2 a
  constructor
  · intro ha
    have := mul_mem (ha k) h2
    rwa [repr_algebraMap, mul_assoc, ← map_mul, mul_inv_cancel₀ hk, map_one, mul_one] at this
  · intro ha j
    rw [repr_algebraMap]
    exact mul_mem ha (h1 j)
end GlobalTheory.WittIntegral
