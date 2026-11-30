-- Prove2me | solution 1 for UpperTheory.Reformulated.B.Re1.lower_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:34:21.970018+00:00
-- url     : https://prove2.me/submissions/0a082140-cce9-4f2f-aaf7-128509070844

import Mathlib
import Definitions.hex_3d.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LowerIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Re1
theorem _root_.solution :
    ∀ {n : ℕ} (P : Fin n → Prop) [inst : DecidablePred P],
    (∀ (a b : Fin n), a ≤ b → P b → P a) → ∀ (b : Fin n), P b ↔ (↑b : ℕ) < (Finset.filter P Finset.univ).card := by
  intro n P _ h b
  exact (Fin.lt_card_filter_univ_iff_apply_of_imp P (fun i j hij => h j i hij)).symm
end UpperTheory.Reformulated.B.Re1
