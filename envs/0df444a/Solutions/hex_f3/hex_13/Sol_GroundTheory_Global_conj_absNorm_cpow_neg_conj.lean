-- Prove2me | solution 1 for GroundTheory.Global.conj_absNorm_cpow_neg_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:54:10.210345+00:00
-- url     : https://prove2.me/submissions/3faa9ddd-f22a-498b-8fd5-fd52ba897a63

import Mathlib
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series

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
open IsDedekindDomain NumberField Filter Topology ComplexConjugate
open GroundTheory GroundTheory.Global
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    conj ((Ideal.absNorm v.asIdeal : ℂ) ^ (-conj s)) = (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) := by
  have harg : (Ideal.absNorm v.asIdeal : ℂ).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]
    exact Real.pi_pos.ne
  rw [← map_neg, Complex.cpow_conj _ _ harg, Complex.conj_conj, Complex.conj_natCast]
end GroundTheory.Global
