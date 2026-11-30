-- Prove2me | solution 1 for GroundTheory.Global.intValuation_le_of_mem_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:02:55.774215+00:00
-- url     : https://prove2.me/submissions/74f2d557-50c1-465f-a4e8-cf91267ae94d

import Mathlib
import Definitions.hex_aa.hex_e5.Def_GroundTheory_GlobalFields_TateThesis_AdeleIdealMeasure
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_eb.hex_e4.Def_GroundTheory_GlobalFields_TateThesis_TraceDualLattice
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual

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
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) {𝔞 : Ideal (𝓞 K)} (h𝔞 : 𝔞 ≠ ⊥)
    {y : 𝓞 K} (hy : y ∈ 𝔞) :
    v.intValuation y ≤ exp (-FractionalIdeal.count K v (𝔞 : FractionalIdeal (𝓞 K)⁰ K)) := by
  rw [FractionalIdeal.count_coe K v h𝔞]
  refine (v.intValuation_le_pow_iff_mem y _).mpr ?_
  have hle := (Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr h𝔞)
      v.associates_irreducible (k := (Associates.mk v.asIdeal).count (Associates.mk 𝔞).factors)).mpr
      le_rfl
  rw [← Associates.mk_pow, Associates.mk_le_mk_iff_dvd, Ideal.dvd_iff_le] at hle
  exact hle hy
end GroundTheory.Global
