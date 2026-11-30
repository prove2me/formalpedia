-- Prove2me | solution 1 for GroundTheory.Global.finiteAdelicChar_mul_indicator_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:00:00.643253+00:00
-- url     : https://prove2.me/submissions/31eadccf-92f3-4ccb-9ad3-810834e4fadb

import Mathlib
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Theorems.hex_a2.hex_03.Thm_GroundTheory_Global_cosetIndicator_zero_eq
import Theorems.hex_a9.hex_48.Thm_GroundTheory_Global_cosetIndicator_mem_finiteSchwartzBruhat
import Theorems.hex_db.hex_e9.Thm_GroundTheory_Global_isLocallyConstant_finiteAdelicChar_mul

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
theorem _root_.solution (a : 𝔸ᶠ[K]) (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (fun y ↦ (finiteAdelicChar K (a * y) : ℂ) *
      (idealFiniteAdeles J : Set 𝔸ᶠ[K]).indicator 1 y) ∈ finiteSchwartzBruhat K := by
  have h := cosetIndicator_mem_finiteSchwartzBruhat J 0
  rw [cosetIndicator_zero_eq] at h
  exact ⟨(isLocallyConstant_finiteAdelicChar_mul a).mul h.1, h.2.mul_left⟩
end GroundTheory.Global
