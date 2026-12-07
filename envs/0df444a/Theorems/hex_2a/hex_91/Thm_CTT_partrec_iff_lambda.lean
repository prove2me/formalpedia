-- Prove2me | Theorems.hex_2a.hex_91.Thm_CTT_partrec_iff_lambda
-- name    : CTT.partrec_iff_lambda
-- status  : Open
-- author  : @LG
-- created : 2026-12-06T17:11:01.774484+00:00
-- url     : https://prove2.me/theorems/2a91a088-e178-5786-a596-fc2889e94d14
-- title:
--   Milestone 2: partial recursive functions and $\lambda$-definable functions coincide (Kleene 1936)
-- statement:
--   **Milestone 2.** For every $f : \mathbb{N} \rightharpoonup \mathbb{N}$: `Nat.Partrec f` if and only if `CTT.LambdaComputable f`.
--
--   The second bridge, the original Church–Kleene equivalence. $\lambda$-definable $\Rightarrow$ partial recursive: decode Church numerals, enumerate $\beta$-reductions by a partial recursive function (semi-decidability of reachability), so "some reduct is a Church numeral of $m$" is $\Sigma_1$. Partial recursive $\Rightarrow$ $\lambda$-definable: zero, successor, projections, composition, primitive recursion (through fixed points of Church-numeral functionals — the recursive call may diverge and the implementing term must then diverge, which is where partiality bites), and minimalization are each implemented by $\lambda$-terms. Both directions are unproved formalization targets here (`sorry`).
-- source:
--   Classical (Kleene 1936; Church 1936/1941). S. C. Kleene, "General recursive functions of natural numbers", Mathematische Annalen 112 (1936), 727-742, https://doi.org/10.1007/BF01565439; and Introduction to Metamathematics, North-Holland, 1952. A. Church, "An unsolvable problem of elementary number theory", American Journal of Mathematics 58 (1936), 345-363, https://doi.org/10.2307/2371045.

import Mathlib
import Definitions.hex_09.hex_48.Def_CTT_Turing
import Definitions.hex_91.hex_71.Def_CTT_Lambda

namespace CTT

/-- Partial recursiveness and lambda-definability agree on all partial
functions `ℕ →. ℕ`. -/
theorem partrec_iff_lambda :
    ∀ f : ℕ →. ℕ, Nat.Partrec f ↔ LambdaComputable f := by
  sorry

end CTT
