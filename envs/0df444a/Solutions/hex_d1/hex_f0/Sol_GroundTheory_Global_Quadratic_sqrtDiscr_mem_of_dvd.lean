-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.sqrtDiscr_mem_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:32:53.99437+00:00
-- url     : https://prove2.me/submissions/320c7610-2edb-4f4a-9fc1-38ed2330282f

import Mathlib
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Theorems.hex_ec.hex_87.Thm_GroundTheory_Global_Quadratic_intCast_mem_iff
import Theorems.hex_0e.hex_e4.Thm_P2M_GroundTheory_Global_Quadratic_sqrtDiscr_sq__1f3ae2067fd3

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
theorem _root_.solution (h : (prime v : ℤ) ∣ discr K) : sqrtDiscr K ∈ w.asIdeal :=
  w.isPrime.mem_of_pow_mem 2 (sqrtDiscr_sq' K ▸ (intCast_mem_iff K v w _).2 h)
end GroundTheory.Global.Quadratic
