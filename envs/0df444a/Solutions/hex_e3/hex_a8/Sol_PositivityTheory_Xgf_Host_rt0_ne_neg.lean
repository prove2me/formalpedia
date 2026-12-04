-- Prove2me | solution 1 for PositivityTheory.Xgf.Host_rt0_ne_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:42:01.130775+00:00
-- url     : https://prove2.me/submissions/a869b58a-526e-4c90-973f-c09e80d8bc14

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_78.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalRootReZeroImSq
import Definitions.hex_2d.hex_95.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_PureTypeLatticesOrthogonal
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace PositivityTheory.Xgf
theorem _root_.solution : H.rt0 ≠ -H.rt0 := by
  intro h
  have h0 : H.rt0 = 0 := by linear_combination h / 2
  have hs := H.sqrt_neg_disc_sq
  rw [h0] at hs
  have hd : (H.d : ℂ) ≠ 0 := by exact_mod_cast H.d_prime.ne_zero
  apply hd
  linear_combination hs
end PositivityTheory.Xgf
