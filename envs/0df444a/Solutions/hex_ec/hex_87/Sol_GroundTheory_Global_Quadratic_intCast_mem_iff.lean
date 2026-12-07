-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.intCast_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:10:04.795063+00:00
-- url     : https://prove2.me/submissions/7f2abaa3-58c2-476a-b6f3-101d9ee4e498

import Mathlib
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Theorems.hex_41.hex_a2.Thm_GroundTheory_Global_DirichletHecke_asIdeal_eq_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Module
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
open RationalSymbol
variable (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
omit [Algebra.IsQuadraticExtension ℚ K]
namespace GroundTheory.Global.Quadratic
theorem _root_.solution (n : ℤ) : (n : 𝓞 K) ∈ w.asIdeal ↔ (prime v : ℤ) ∣ n := by
  have hover : v.asIdeal = w.asIdeal.under (𝓞 ℚ) := Ideal.LiesOver.over
  rw [show (n : 𝓞 K) = algebraMap (𝓞 ℚ) (𝓞 K) (n : 𝓞 ℚ) from (map_intCast _ n).symm,
    ← Ideal.mem_comap]
  change (n : 𝓞 ℚ) ∈ w.asIdeal.under (𝓞 ℚ) ↔ _
  rw [← hover, DirichletHecke.asIdeal_eq_span, Ideal.mem_span_singleton,
    ← map_dvd_iff Rat.ringOfIntegersEquiv, map_natCast, map_intCast]
  norm_cast
end GroundTheory.Global.Quadratic
