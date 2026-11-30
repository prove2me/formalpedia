-- Prove2me | Theorems.hex_37.hex_cd.Thm_OnlineSteinitz_Reduction_router_finite_measurable
-- name    : OnlineSteinitz.Reduction.router_finite_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:33:45.647301+00:00
-- url     : https://prove2.me/theorems/37cd5aef-e743-482c-9f6f-9944d14a6377
-- title:
--   A run of Algorithm 1 is a finitely-valued measurable function of the tapes
-- statement:
--   Let the tape space $\Omega$ carry a $\sigma$-algebra and suppose each signer at an internal node is measurable in its tape for every fixed history and incoming vector. Then, for every fixed input stream $xs$, the complete run of Algorithm 1, viewed as a function of the tape assignment $\omega\in\Omega^{\mathrm{nodes}}$ (with the product $\sigma$-algebra),
--
--   1. takes only finitely many values, and
--   2. each of its level sets $\{\omega : \text{run}(\omega)=r\}$ is measurable.
--
--   This is the measurability input behind the probabilistic parts of Theorem 2.1: every event or exponential moment built from the run is measurable, and bounded functions of it are integrable, without restricting the input vectors.
-- source:
--   Matteo Russo and Jiaye Wei, The Online Steinitz Problem, STOC 2027 submission #22, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/22.pdf, Theorem 2.1 (pp.6–7), measurability needed for the probabilistic statements

import Definitions.hex_5c.hex_a3.Def_OnlineSteinitz_Reduction_Analysis

open scoped BigOperators
namespace OnlineSteinitz.Reduction

theorem router_finite_measurable {T : ℕ} {E Ω : Type*} [MeasurableSpace Ω]
    (rules : Node T → Signer E Ω) (hr : ∀ u ∈ internalNodes T, MeasurableSigner (rules u))
    (xs : List E) :
    (Set.range (fun η : Node T → Ω => execute rules η xs)).Finite ∧
      ∀ r : Run T E, MeasurableSet {η : Node T → Ω | execute rules η xs = r} := by sorry

end OnlineSteinitz.Reduction
