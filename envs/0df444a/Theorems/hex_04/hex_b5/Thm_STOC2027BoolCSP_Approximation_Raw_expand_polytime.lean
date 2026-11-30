-- Prove2me | Theorems.hex_04.hex_b5.Thm_STOC2027BoolCSP_Approximation_Raw_expand_polytime
-- name    : STOC2027BoolCSP.Approximation.Raw.expand_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:33:41.902977+00:00
-- url     : https://prove2.me/theorems/04b59269-f565-577a-a40c-6c0cf0c8ce3d
-- title:
--   Conjunction expansion of Section 2 in polynomial time
-- statement:
--   The conjunction expansion of Section 2 is computed in polynomial time.
--
--   Fix $k \ge 5$. There is a map $f$ on raw instances, computable in polynomial time by a multi-tape Turing machine, such that for every instance $I$ of Boolean Max-$k$-CSP with nonnegative weights,
--   $$f(\mathrm{raw}(I)) = \mathrm{raw}\big(\mathcal{C}_k(I)\big),$$
--   where $\mathcal{C}_k(I)$ is the instance of signed $k$-conjunctions produced by the expansion of Section 2 (one conjunction for each accepting assignment of the distinct variables of each constraint, padded by private filler variables and replaced by all signed completions, each with the constraint's weight).
--
--   Since $k$ is fixed, each constraint produces at most $4^k$ conjunctions, so the expansion has polynomial size.
--
--   **Formalization Note** `expandInst k I`; raw data and encodings are those of `STOC2027BoolCSP_Approximation_RawDataU`.
-- source:
--   Approximation and Even Arity Hardness for Boolean Constraint Satisfaction (mission resource paper), Section 7 (Implementation, pp. 12-16)

import Mathlib
import Definitions.hex_10.hex_72.Def_STOC2027BoolCSP_Approximation_Instance
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_8a.hex_ae.Def_STOC2027BoolCSP_Approximation_Pipeline
import Definitions.hex_c2.hex_e7.Def_STOC2027BoolCSP_Approximation_SDPSolver
import Definitions.hex_09.hex_ea.Def_STOC2027BoolCSP_Approximation_ScoreFactor
import Definitions.hex_82.hex_92.Def_STOC2027BoolCSP_Approximation_Sampler
import Definitions.hex_e2.hex_4f.Def_STOC2027BoolCSP_Approximation_RawDataU

namespace STOC2027BoolCSP.Approximation.Raw

open Turing.MultiTapeTM

/-- The conjunction expansion of Section 2 is computed in polynomial time on raw data. -/
theorem expand_polytime (k : ℕ) (hk : 5 ≤ k) :
    ∃ f : RawInst → RawInst, ComputableInPolyTime f encRawInst encRawInst ∧
      ∀ I : Instance, I.IsMaxkCSP k → f (rawInst I) = rawConj (expandInst k I) := by sorry

end STOC2027BoolCSP.Approximation.Raw
