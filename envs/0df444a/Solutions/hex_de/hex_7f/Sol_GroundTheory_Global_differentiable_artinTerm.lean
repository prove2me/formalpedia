-- Prove2me | solution 1 for GroundTheory.Global.differentiable_artinTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:47:42.985489+00:00
-- url     : https://prove2.me/submissions/e45b0e1e-27e2-414a-9143-467a50164d1b

import Mathlib
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
import Theorems.hex_72.hex_d8.Thm_GroundTheory_Global_one_lt_absNorm_asIdeal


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
theorem _root_.solution (f : Gal(L/K) → ℂ) (v : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
    Differentiable ℂ fun s => artinTerm K L f s v m := by
  have hN : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (by have := one_lt_absNorm_asIdeal v; omega)
  unfold artinTerm
  exact (((differentiable_neg.const_cpow (Or.inl hN)).pow m).const_mul _).div_const _
end GroundTheory.Global
