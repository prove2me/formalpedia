-- Prove2me | solution 1 for GroundTheory.Global.isCompact_idealFiniteAdeles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T10:09:37.328445+00:00
-- url     : https://prove2.me/submissions/6550e739-a2c3-4000-a697-9db038bb99c2

import Mathlib
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Theorems.hex_04.hex_d4.Thm_GroundTheory_Global_idealFiniteAdeles_eq_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Measure WithZero
  Topology Filter
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    IsCompact (idealFiniteAdeles I : Set 𝔸ᶠ[K]) := by
  rw [idealFiniteAdeles_eq_smul]
  exact (isCompact_integralFiniteAdeles K).smul _
end GroundTheory.Global
