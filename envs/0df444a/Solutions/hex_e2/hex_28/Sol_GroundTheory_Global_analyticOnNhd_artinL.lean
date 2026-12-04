-- Prove2me | solution 1 for GroundTheory.Global.analyticOnNhd_artinL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:48:13.309285+00:00
-- url     : https://prove2.me/submissions/0b87ebd5-15d1-4129-a31f-70f99146dfe1

import Mathlib
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
import Theorems.hex_5b.hex_3a.Thm_GroundTheory_Global_differentiableOn_artinL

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
theorem _root_.solution (f : Gal(L/K) → ℂ) :
    AnalyticOnNhd ℂ (artinL K L f) {s | 1 < s.re} :=
  (differentiableOn_artinL f).analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
end GroundTheory.Global
