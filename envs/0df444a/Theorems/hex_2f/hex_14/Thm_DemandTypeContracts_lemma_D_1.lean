-- Prove2me | Theorems.hex_2f.hex_14.Thm_DemandTypeContracts_lemma_D_1
-- name    : DemandTypeContracts.lemma_D_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:03:32.31718+00:00
-- url     : https://prove2.me/theorems/2f14ab9b-6bd3-519d-9f60-cb4e329945bd
-- title:
--   Lemma D.1 — upward one-price characterization
-- statement:
--   A nonnegative set function belongs to the demand type of V iff every strictly positive increase in one price admits a new demanded bundle that is unchanged or differs by a vector in V.
--
--   Differences from the source: none.
-- source:
--   arXiv:2604.15125v1, Lemma D.1, p. 28

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Lemma D.1, p. 28. -/
theorem lemma_D_1 :
    ∀ {n : ℕ} (V : Cover n) (f : Valuation n), IsDemandCover V →
      (f ∈ demandType V ↔ NonnegativeValuation f ∧
        ∀ (p : Price n) (i : Fin n) (delta : ℝ), 0 < delta →
          ∀ S, IsDemanded f p S → ∃ T, IsDemanded f (onePriceIncrease p i delta) T ∧
            (T = S ∨ (fun j => indicator T j - indicator S j) ∈ V)) := by sorry

end DemandTypeContracts
