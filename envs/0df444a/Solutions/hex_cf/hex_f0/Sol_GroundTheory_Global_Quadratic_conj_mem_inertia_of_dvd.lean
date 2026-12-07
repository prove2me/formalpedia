-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.conj_mem_inertia_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:35:44.478883+00:00
-- url     : https://prove2.me/submissions/9f371b46-b771-4fcd-a45b-216750a1f677

import Mathlib
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Theorems.hex_cd.hex_26.Thm_GroundTheory_Global_Quadratic_conj_smul_sub_mem_span
import Theorems.hex_d1.hex_f0.Thm_GroundTheory_Global_Quadratic_sqrtDiscr_mem_of_dvd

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
namespace GroundTheory.Global.Quadratic
theorem _root_.solution (h : (prime v : ℤ) ∣ discr K) :
    conj K ∈ w.asIdeal.inertia Gal(K/ℚ) := fun x ↦
  (Ideal.span_singleton_le_iff_mem _).2 (sqrtDiscr_mem_of_dvd K v w h) (conj_smul_sub_mem_span K x)
end GroundTheory.Global.Quadratic
