-- Prove2me | solution 1 for GlobalTheory.Cris.ExpBij.dpFil_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:04:00.310531+00:00
-- url     : https://prove2.me/submissions/f8160af3-17f5-4ead-af3e-31b2c475799f

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.ExpBij
variable {B : Type} [CommRing B] {J : Ideal B}
variable (δ : DividedPowers J)
set_option autoImplicit false
open DividedPowers
variable {B : Type} [CommRing B] {J : Ideal B}
variable (δ : DividedPowers J)
namespace GlobalTheory.Cris.ExpBij
namespace _root_.GlobalTheory.Cris.ExpBij
theorem _root_.solution {m n : ℕ} (h : m ≤ n) :
    _root_.GlobalTheory.Cris.ExpBij.dpFil δ n ≤ _root_.GlobalTheory.Cris.ExpBij.dpFil δ m := by
  refine Ideal.span_mono ?_
  rintro x ⟨l, hl, hs, rfl⟩
  exact ⟨l, hl, h.trans hs, rfl⟩
end _root_.GlobalTheory.Cris.ExpBij
end GlobalTheory.Cris.ExpBij
