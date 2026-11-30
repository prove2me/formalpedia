-- Prove2me | solution 1 for CoverDenseAlt.sqAt_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:22:47.399707+00:00
-- url     : https://prove2.me/submissions/2c658387-f492-48a6-afa9-362a09c4d148

import Definitions.hex_e5.hex_fd.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_NormDegreeLeOfMetricBoundedMap
import Definitions.hex_af.hex_11.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_StandardHermitianBundleSemistable
import Definitions.hex_3f.hex_e1.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SlopeMaxLeOfComparableMetric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
open CoverDenseAlt
variable {K : Type} [Field K] [NumberField K]
namespace CoverDenseAlt
theorem _root_.solution (r : ℕ) (σ : K →+* ℂ) (y : Fibre σ (Fin r → 𝓞 K)) :
    sqAt (HermitianBundle.standard K r) σ y = ∑ a, ‖standardCoord K σ (Fin r) y a‖ ^ 2 := by
  have h := HermitianMetric.standard_inner K (Fin r) σ y y
  unfold sqAt
  erw [h]
  simp only [Complex.conj_mul', Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
end CoverDenseAlt
