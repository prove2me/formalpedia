-- Prove2me | solution 1 for GlobalTheory.GoodDepth.vwUnit_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:25:51.913993+00:00
-- url     : https://prove2.me/submissions/aa681f41-a6a2-4d80-ae84-2c283291ff54

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_c0.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalizedLatticeExponentEqRoundedDepthGoodPlace
import Theorems.hex_04.hex_00.Thm_GlobalTheory_GoodDepth_vwUnit_nat
import Theorems.hex_25.hex_02.Thm_Formalism_EigenvalueLevelCeiling_plc_prime
import Theorems.hex_18.hex_f5.Thm_PI_UnitaryGroupMassFormula_UnipVal_Main_plc_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.GoodDepth
open Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {K : Type} [Field K] [NumberField K] [StarRing K] (v : HeightOneSpectrum (𝓞 K))
namespace GlobalTheory.GoodDepth
theorem _root_.solution {p : ℕ} (hp : p.Prime) (h : plc v ≠ p) : (p : K) ≠ 0 ∧ Formalism.DivisionValues.vw v (p : K) = 0 :=
  vwUnit_nat v fun hd => h ((Nat.prime_dvd_prime_iff_eq (plc_prime v) hp).1 hd)
end GlobalTheory.GoodDepth
