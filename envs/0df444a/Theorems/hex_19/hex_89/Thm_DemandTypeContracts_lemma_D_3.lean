-- Prove2me | Theorems.hex_19.hex_89.Thm_DemandTypeContracts_lemma_D_3
-- name    : DemandTypeContracts.lemma_D_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:04:23.200403+00:00
-- url     : https://prove2.me/theorems/19891fb7-e563-55b1-a702-551183e58d26
-- title:
--   Lemma D.3 (corrected: Proposition 3.1(1), nonzero normals, monotone functions)
-- statement:
--   The nonzero ternary vectors with at most one positive and at most one negative coordinate form the minimal demand-cover family of the monotone gross-substitutes functions: in each positive dimension they are exactly the facet normals occurring for such functions.
--
--   Differences from the source:
--   - correction: Proposition 3.1(2) → Proposition 3.1(1); reason: the proof explicitly describes the gross-substitutes cover with at most one positive and one negative entry
--   - correction: the printed coordinate description includes 0 → the cover contains only nonzero vectors; reason: 0 is never a facet normal and the proof treats only nonzero vectors
--   - correction: the class of gross substitutes functions f : 2^[n] → R≥0 → the monotone gross substitutes functions; reason: Definitions 2.1–2.3 quantify over prices p ≥ 0 only, and the paper states on p. 7 that it focuses on monotone set functions; without monotonicity the printed claim is false (DISPROOF.md); counterexample: n = 2, f(∅) = 10 and f(S) = 0 otherwise: at every p ≥ 0 only ∅ is demanded, so f is GS and gross complements, but at p = (−5,−5) exactly ∅ and {1,2} are demanded, so (1,1) ∈ V(f)
-- source:
--   arXiv:2604.15125v1, Lemma D.3, p. 28

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Lemma D.3, p. 28; the printed cross-reference 3.1(2)
is corrected to the gross-substitutes cover in Proposition 3.1(1). -/
theorem lemma_D_3 : IsMinimalCoverFamily grossSubstitutesClass gsCover := by sorry

end DemandTypeContracts
