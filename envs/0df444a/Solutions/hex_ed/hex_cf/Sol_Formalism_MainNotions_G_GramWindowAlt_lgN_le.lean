-- Prove2me | solution 1 for Formalism.MainNotions.G.GramWindowAlt.lgN_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T13:11:37.855657+00:00
-- url     : https://prove2.me/submissions/9ccc6c93-0867-4aa9-bde9-8b0ef28fae8f

import Definitions.hex_e2.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_FirstCoefficientLeDiv
import Definitions.hex_e6.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_InitialPointNumericBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
private theorem twentyfive_le_p_of_segFacts (hS : SegFacts C0 CE1 CE2 X) : (25 : ℝ) ≤ X.L.p := by
  have hm4 : (4 : ℝ) ≤ X.L.m := by exact_mod_cast hS.hF.m4
  nlinarith [hS.hF.p_ge]
end Formalism.MainNotions.G.GramWindowAlt
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
namespace Formalism.MainNotions.G.GramWindowAlt
theorem _root_.solution (hS : SegFacts C0 CE1 CE2 X) : (lgN X.p (aBig X) X.r : ℝ) ≤ lgA X.p X.L.a X.r + 1 := by
  have hF := hS.hF
  have hp25 := twentyfive_le_p_of_segFacts hS
  have hp1 : (1 : ℝ) < X.p := by
    show (1 : ℝ) < X.L.p
    linarith
  have ha1 : (1 : ℝ) ≤ X.L.a := hF.a1
  have ha1N : 1 ≤ X.L.a := by exact_mod_cast hF.a1
  have hm4 : (4 : ℝ) ≤ X.L.m := by exact_mod_cast hF.m4
  have hs : 2 * (X.s : ℝ) + 2 ≤ X.L.m := by exact_mod_cast hF.s_le
  have hyN : 8 * aBig X + X.r ≠ 0 := by
    apply Nat.pos_iff_ne_zero.mp
    unfold aBig
    have := Nat.mul_pos (by omega : 0 < 3 * X.s + 2) (by omega : 0 < X.L.a)
    omega
  have hpow := Nat.pow_log_le_self X.p hyN
  have hyR : (0 : ℝ) < ((8 * aBig X + X.r : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hyN
  have hlog : ((Nat.log X.p (8 * aBig X + X.r) : ℕ) : ℝ) ≤ Real.logb X.p ((8 * aBig X + X.r : ℕ) : ℝ) := by
    rw [Real.le_logb_iff_rpow_le hp1 hyR, Real.rpow_natCast]
    exact_mod_cast hpow
  have hs0 : (0 : ℝ) ≤ X.s := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ X.r := Nat.cast_nonneg _
  have hyle : ((8 * aBig X + X.r : ℕ) : ℝ) ≤ (3 * (X.s : ℝ) + 2) * (8 * X.L.a + X.r) := by
    unfold aBig
    push_cast
    nlinarith
  have hA : (0 : ℝ) < 8 * X.L.a + X.r := by linarith
  have hB : (0 : ℝ) < 3 * (X.s : ℝ) + 2 := by linarith
  have h2 : Real.logb X.p ((8 * aBig X + X.r : ℕ) : ℝ)
      ≤ Real.logb X.p ((3 * (X.s : ℝ) + 2) * (8 * X.L.a + X.r)) :=
    Real.logb_le_logb_of_le hp1 hyR hyle
  rw [Real.logb_mul hB.ne' hA.ne'] at h2
  have h3 : Real.logb X.p (3 * (X.s : ℝ) + 2) ≤ 1 := by
    rw [Real.logb_le_iff_le_rpow hp1 hB, Real.rpow_one]
    show 3 * (X.s : ℝ) + 2 ≤ X.L.p
    nlinarith [hF.p_ge]
  unfold lgN lgA
  push_cast
  linarith
end Formalism.MainNotions.G.GramWindowAlt
