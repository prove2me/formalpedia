-- Prove2me | solution 1 for GlobalTheory.SepReal.IntBd.rpow_neg_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:28:23.954571+00:00
-- url     : https://prove2.me/submissions/2b750290-3f51-406a-ad62-99aacc5ea221

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_0d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateCoefficientIntegralBoundsOfUnitaryLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.IntBd
variable {m : ℕ} {ε : Fin m → Bool}
namespace GlobalTheory.SepReal.IntBd
theorem _root_.solution {x y k : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hk : 0 ≤ k) : y ^ (-k) ≤ x ^ (-k) := by
  rw [Real.rpow_neg (hx.le.trans hxy), Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx k) (Real.rpow_le_rpow hx.le hxy hk)
end GlobalTheory.SepReal.IntBd
