-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Ar.arith1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:42:14.156058+00:00
-- url     : https://prove2.me/submissions/1177fd0b-9ae7-42c2-9ed1-1fd0b37c945c

import Definitions.hex_10.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_OldestFar
import Definitions.hex_cb.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_FortyEightBoundArith
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.PairMembershipBlocks.Ar
namespace Formalism.MainNotions.PairMembershipBlocks.Ar
theorem _root_.solution (dw a Bo Yk Pg PL PD sl : ℝ) (hPg : 0 < Pg) (hPL : 0 < PL) (hYk : 0 < Yk) (hBo : 0 ≤ Bo)
    (ha : 0 ≤ a) (h1 : dw ≤ 3 * a / Pg) (h2 : a ≤ Bo * PD) (h3 : PD * PL ≤ Pg) (h4 : 48 * Yk ≤ PL)
    (h5 : Bo / Yk ≤ 2 * sl) : dw ≤ 1 / 8 * sl := by
  have e1 : a / Pg ≤ Bo / PL := by
    rw [div_le_div_iff₀ hPg hPL]
    nlinarith [mul_le_mul_of_nonneg_left h3 hBo, mul_le_mul_of_nonneg_right h2 hPL.le]
  have e2 : Bo / PL ≤ Bo / (48 * Yk) := div_le_div_of_nonneg_left hBo (by positivity) h4
  have e3 : Bo / (48 * Yk) = (Bo / Yk) / 48 := by
    field_simp
  have e4 : 3 * a / Pg = 3 * (a / Pg) := by ring
  linarith
end Formalism.MainNotions.PairMembershipBlocks.Ar
