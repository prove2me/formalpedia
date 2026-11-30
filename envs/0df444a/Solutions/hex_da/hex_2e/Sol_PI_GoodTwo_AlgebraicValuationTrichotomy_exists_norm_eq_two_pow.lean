-- Prove2me | solution 1 for PI.GoodTwo.AlgebraicValuationTrichotomy.exists_norm_eq_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:41:04.20445+00:00
-- url     : https://prove2.me/submissions/83345a11-dfa4-4755-8e90-0e9d2d161482

import Definitions.hex_14.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_AlgebraMapMkO
import Definitions.hex_0d.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ExistsNormEqTwoPow
import Theorems.hex_4f.hex_77.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_core
import Theorems.hex_ba.hex_29.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_noRoot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.GoodTwo PI.GoodTwo.AlgebraicValuationTrichotomy
open NumberField QuadraticAlgebra
open scoped nonZeroDivisors
namespace PI.GoodTwo.AlgebraicValuationTrichotomy
theorem _root_.solution (d : ℕ) (hd : Squarefree d) (h7 : d % 8 = 7) :
    ∃ (h : ℕ) (x y : ℤ), 0 < h ∧ Odd y ∧
      x ^ 2 + x * y + (((d + 1) / 4 : ℕ) : ℤ) * y ^ 2 = 2 ^ h := by
  have hm : 1 ≤ (d + 1) / 4 := by omega
  have : Fact (∀ r : ℚ, r ^ 2 ≠ -(((d + 1) / 4 : ℕ) : ℚ) + 1 * r) :=
    ⟨noRoot _ hm⟩
  exact core ((d + 1) / 4) d hd (by omega) ⟨(d + 1) / 8, by omega⟩
end PI.GoodTwo.AlgebraicValuationTrichotomy
