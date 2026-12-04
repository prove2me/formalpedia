-- Prove2me | solution 1 for GroundTheory.Global.summable_artinMajorant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:55:45.559575+00:00
-- url     : https://prove2.me/submissions/dd0fc321-1424-4588-8c8c-58dddcf93e49

import Mathlib
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
import Theorems.hex_0a.hex_f6.Thm_GroundTheory_Global_summable_absNorm_rpow_neg_place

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
theorem _root_.solution {C : ℝ} (hC0 : 0 ≤ C) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun p : HeightOneSpectrum (𝓞 K) × ℕ =>
      2 * C * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ) * (1 / 2) ^ p.2 :=
  Summable.mul_of_nonneg ((summable_absNorm_rpow_neg_place hσ).mul_left (2 * C))
    summable_geometric_two (fun v => by positivity) (fun m => by positivity)
end GroundTheory.Global
