-- Prove2me | Theorems.hex_04.hex_86.Thm_FullHolant_Supplement_lemma_F_5_2_multiplicities
-- name    : FullHolant.Supplement.lemma_F_5_2_multiplicities
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:01:33.221132+00:00
-- url     : https://prove2.me/theorems/0486ed61-c63b-5ee3-ba90-34baad9cea5b
-- title:
--   Lemma F.5.2 (multiplicity lists) — for large $k$, $n^{\pm} = \pm u + kv$ are nonnegative with total half-charges $\pm d$
-- statement:
--   Let $C$ be a finite set of half-charges, written as $c \mapsto \mathrm{ch}(c) \in \mathbb Z$. Let $v \in \mathbb Z_{>0}^C$ satisfy $\sum_c v_c\,\mathrm{ch}(c) = 0$, and let $u \in \mathbb Z^C$ satisfy $\sum_c u_c\,\mathrm{ch}(c) = d$. Then there is $k \in \mathbb N$ such that both
--   $$n^+ = u + kv, \qquad n^- = -u + kv$$
--   have nonnegative entries, and
--   $$\sum_c n^+_c\,\mathrm{ch}(c) = d, \qquad \sum_c n^-_c\,\mathrm{ch}(c) = -d.$$
--
--   In Lemma F.5.2, $v$ comes from pairing positive and negative half-charges, and $u$ comes from Bézout's identity. The vectors $n^{\pm}$ are the multiplicities of the tensor products whose chosen inputs have half-charge $\pm d$. Repeated $X$ self-loops then turn these into the outputs $P, N$.
--
--   **Formalization Note.** The proof takes $k = \sum_c |u_c|$. Half-charges are given as an integer-valued function on an arbitrary finite index type.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.5.2 ('Bézout's identity ... supplies an integer vector u ∈ Z^C with Σ_c u_c c = d. The entries of u need not be nonnegative, but every entry of v is positive. Consequently, for all sufficiently large nonnegative integers k, both vectors n+ = u + kv, n− = −u + kv are nonnegative integer vectors, while their total half-charges remain d and −d, respectively.'), p.F-26 (PDF p.44).

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset

namespace FullHolant.Supplement

theorem lemma_F_5_2_multiplicities {C : Type} [Fintype C] (ch u v : C → ℤ) (d : ℤ)
    (hv : ∀ c, 0 < v c) (hv0 : ∑ c, v c * ch c = 0) (hu : ∑ c, u c * ch c = d) :
    ∃ k : ℕ, (∀ c, 0 ≤ u c + k * v c ∧ 0 ≤ -u c + k * v c) ∧
      ∑ c, (u c + k * v c) * ch c = d ∧ ∑ c, (-u c + k * v c) * ch c = -d := by sorry

end FullHolant.Supplement
