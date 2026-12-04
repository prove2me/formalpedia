-- Prove2me | solution 1 for GroundTheory.Global.artinTerm_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:56:31.309485+00:00
-- url     : https://prove2.me/submissions/ecb26f47-9b31-460f-af29-2d35cea5c969

import Mathlib
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
import Theorems.hex_ed.hex_c8.Thm_GroundTheory_Global_localAverage_add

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
theorem _root_.solution (f₁ f₂ : Gal(L/K) → ℂ) (s : ℂ) (v : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
    artinTerm K L (f₁ + f₂) s v m = artinTerm K L f₁ s v m + artinTerm K L f₂ s v m := by
  rw [artinTerm, artinTerm, artinTerm, localAverage_add, add_mul, add_div]
end GroundTheory.Global
