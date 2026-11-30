-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.wu_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:00:37.770895+00:00
-- url     : https://prove2.me/submissions/e20f9d9a-91ec-4531-b0f2-a8cd58eae044

import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_a2.hex_7b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WdimUp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {r : ℕ} (f g : Fin r → ℤ) (l0 : Fin r) (c : ℤ) (h0 : f l0 - g l0 = c) (h : ∀ l, l ≠ l0 → f l = g l) :
    ∑ l, f l - ∑ l, g l = c := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single l0]
  · exact h0
  · intro b _ hb
    rw [h b hb, sub_self]
  · intro hn
    exact absurd (Finset.mem_univ _) hn
end Formalism.MainNotions.ColumnSystems.Pf
