-- Prove2me | Theorems.hex_37.hex_92.Thm_CityAIROM_cr_bf
-- name    : CityAIROM.cr_bf
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:37.500438+00:00
-- url     : https://prove2.me/theorems/3792c49a-c8ab-5c29-b44f-cd7ea889a6b9
-- title:
--   Salted collision resistance in the bit-fixing model
-- statement:
--   Let $H:K\times X\to Y$, let $f$ be a partial assignment fixing at most $P$ points, and let $B(a)$ make at most $T$ queries on each salt $a$ (it may depend on $f$) and output $(x,x')$. The game accepts iff $x\ne x'$ and $H(a,x)=H(a,x')$. For uniform $a\in K$ and $H$ uniform among the functions consistent with $f$,
--   $$\Pr\big[\text{accept}\big]\le\frac{P}{|K|}+\frac{(T+2)(T+1)}{2|Y|}.$$
-- source:
--   S. Coretti, Y. Dodis, S. Guo, J. Steinberger, Random oracles and non-uniformity, EUROCRYPT 2018, https://eprint.iacr.org/2017/937 (salted collision resistance in the BF-ROM; explicit constants are ours).

import Mathlib
import Definitions.hex_c9.hex_5e.Def_CityAIROM

namespace CityAIROM

/-- **Salted collision resistance in the bit-fixing random-oracle model (CDGS18).** For
`H : K × X → Y`, every partial assignment `f` fixing at most `P` points and every online
adversary `B` making at most `T` queries on each salt (which may depend arbitrarily on `f`),
the salted collision game with a uniform salt `a ∈ K` is won with probability at most
`P/K + (T + 2)(T + 1)/(2M)` when `H` is uniform among the functions consistent with `f`. -/
theorem cr_bf {K X Y : Type} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {T P : ℕ} (B : K → OComp (K × X) Y (X × X))
    (hB : ∀ a, (B a).QueryBounded T) (f : K × X → Option Y) (hf : fixedCard f ≤ P) :
    probBF f (fun H a => (crGame B a).eval H = true) ≤
      (P : ℝ) / (Fintype.card K : ℝ) +
        ((T + 2) * (T + 1) : ℕ) / (2 * (Fintype.card Y : ℝ)) := by sorry

end CityAIROM
