-- Prove2me | Theorems.hex_10.hex_96.Thm_DemandTypeContracts_lemma_D_5
-- name    : DemandTypeContracts.lemma_D_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:03:39.584675+00:00
-- url     : https://prove2.me/theorems/1096f3d5-7812-5054-bfa4-b340f22c0631
-- title:
--   Lemma D.5 (corrected: nonzero normals, monotone functions)
-- statement:
--   The nonzero ternary vectors with at most two nonzero coordinates form the minimal demand-cover family of the monotone GSC+ functions.
--
--   Differences from the source:
--   - correction: the printed coordinate description includes 0 → the cover contains only nonzero vectors; reason: 0 is never a facet normal
--   - correction: the class of GSC+ functions f : 2^[n] → R≥0 → the monotone GSC+ functions; reason: Definitions 2.1–2.3 quantify over prices p ≥ 0 only, and the paper states on p. 7 that it focuses on monotone set functions; without monotonicity the printed claim is false (DISPROOF.md); counterexample: n = 3, f(∅) = 10 and f(S) = 0 otherwise: at every p ≥ 0 only ∅ is demanded, so f is GSC and GSC+, but at p = (−10/3,−10/3,−10/3) exactly ∅ and [3] are demanded, so (1,1,1) ∈ V(f)
-- source:
--   arXiv:2604.15125v1, Lemma D.5, p. 29

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Lemma D.5, p. 29. -/
theorem lemma_D_5 : IsMinimalCoverFamily gscPlusClass gscPlusCover := by sorry

end DemandTypeContracts
