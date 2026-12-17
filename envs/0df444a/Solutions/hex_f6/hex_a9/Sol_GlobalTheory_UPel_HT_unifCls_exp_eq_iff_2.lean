-- Prove2me | solution 2 for GlobalTheory.UPel.HT.unifCls_exp_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:18:48.743595+00:00
-- url     : https://prove2.me/submissions/cde4ce76-cea1-474b-a44b-78c51c2d1394

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_76.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFormTwoSmulAndKerStatement
import Definitions.hex_44.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingComplexValueUniqueStatement
import Definitions.hex_e6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedComplexFibreMarkedLatticeClass
import Theorems.hex_56.hex_4f.Thm_GlobalTheory_UPel_HT_unifCls_exp_one_iff
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
namespace GlobalTheory.UPel.HT
theorem _root_.solution {n : ℕ} (hn : 0 < n) (x y : ℤ) :
    Complex.exp (-(2 * Real.pi * Complex.I) * (x : ℂ) / n) = Complex.exp (-(2 * Real.pi * Complex.I) * (y : ℂ) / n) ↔
      (n : ℤ) ∣ x - y := by
  rw [← unifCls_exp_one_iff hn, ← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub]
  congr! 2
  push_cast
  ring
end GlobalTheory.UPel.HT
