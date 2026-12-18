-- Prove2me | Theorems.hex_22.hex_90.Thm_MixedPB_proposition_5_mes_can_violate_ejr
-- name    : MixedPB.proposition_5_mes_can_violate_ejr
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:08:34.028138+00:00
-- url     : https://prove2.me/theorems/22902bdb-ab61-5442-9a24-48e9156bfa54
-- title:
--   Proposition 5 — MES can violate alpha-budget EJR
-- statement:
--   There is an empty-preselection instance on which every Definition-7 pre-allocation method admits an MES run whose outcome violates $\alpha$-budget EJR.
--
--   Differences from the source:
--   - encoding: “any pre-allocation method” → universal quantification over every admissible payment/rebalancing profile at the empty pre-selected set; reason: all such methods reduce to the same initial profile there.
-- source:
--   arXiv:2606.23320v2, Proposition 5, PDF p. 27

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_c0.hex_5b.Def_MixedPB_Preallocation

set_option autoImplicit false

namespace MixedPB

/-- Proposition 5, PDF p. 27.  The pre-selected set is empty, so this one
counterexample applies to every Definition-7 pre-allocation method; an admissible
MES tie-breaking witnessing failure is existential. -/
theorem proposition_5_mes_can_violate_ejr :
    ∃ (n m : ℕ) (I : Instance n (Fin m)) (α : ℝ), 0 < α ∧ α ≤ 1 ∧
      ∀ π b : Fin n → ℝ, IsPreallocationProfile I ∅ α π b →
        ∃ Pstar : Finset (Fin m),
          IsCostMESOutcome I ∅ b Pstar ∧ ¬ EJR I α Pstar := by sorry

end MixedPB
