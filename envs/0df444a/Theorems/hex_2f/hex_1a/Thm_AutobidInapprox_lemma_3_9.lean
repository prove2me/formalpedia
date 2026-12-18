-- Prove2me | Theorems.hex_2f.hex_1a.Thm_AutobidInapprox_lemma_3_9
-- name    : AutobidInapprox.lemma_3_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:54:31.780498+00:00
-- url     : https://prove2.me/theorems/2f1a4b9d-0311-58ed-a7fc-46cf51b77399
-- title:
--   Lemma 3.9 — NOT gadget (corrected: nondegenerate original items)
-- statement:
--   Let $\varepsilon>0$ and let $a$ be an autobidder of an instance $I$ without signals (nonnegative data, $M\ge1$) in which every item is valued positively by some autobidder or has a positive reserve price. There is a conservative extension $I'$ of $I$ without signals, with a new output autobidder $o$, such that in every autobidding equilibrium of $I'$ in which the multiplier $m$ of $a$ lies in $[1,1+\varepsilon]\cup\{M\}$, the output multiplier $\bar m$ satisfies $\bar m\in[1,1+2\varepsilon]$ if $m=M$, and $\bar m=M$ otherwise.
--
--   Differences from the source:
--   - reading: "There is a conservative extension that produces an output autobidder whose multiplier m̄ satisfies, in equilibrium, …" → for every instance I and input autobidders, there exist a conservative extension I' (types, embeddings, data, item reserve prices allowed as in Tables 2-3) and a new autobidder o such that every equilibrium of I' with inputs in [1, 1+ε] ∪ {M} satisfies the output condition; reason: the gadget is built on top of whatever instance contains the input autobidders; reserve prices are a convenience of the paper's model (Remark 2.2)
--   - correction: any instance containing the input autobidders → every original item is valued positively by some original autobidder or carries a positive item reserve price; reason: if an original item has value 0 for everybody and no reserve, any new autobidder (value 0) ties at bid 0 and can obtain a share of it, so no extension adding an autobidder is conservative and the lemma fails, e.g. for an instance with the input autobidders and one zero-valued item (any multipliers with zero allocations form an equilibrium). Excluded cases: instances with an item that nobody values and that has no reserve price
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Lemma 3.9, p. 14 (PDF 16); Table 3; proof p. 28 (PDF 30)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_81.hex_4f.Def_AutobidInapprox_Extension

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Lemma 3.9 (Negation)** (arXiv:2602.09110v1, pp. 14, 28; corrected: every original item has a
positive value or a positive reserve price). Let `ε > 0` and let `a` be an autobidder of an instance
`I` without signals in which every item is valued positively by some autobidder or carries a positive
item reserve price. There is a conservative extension `I'` of `I` (without signals) with a new output
autobidder `o` such that in every autobidding equilibrium of `I'` in which the multiplier `m` of `a`
lies in `[1, 1 + ε] ∪ {M}`, the output multiplier `m̄` satisfies `m̄ ∈ [1, 1 + 2ε]` if `m = M`, and
`m̄ = M` otherwise. -/
theorem lemma_3_9 (ε : ℝ) (hε : 0 < ε) {N S : Type} [Fintype N] [Fintype S]
    (I : Instance N S) (hI : I.Valid) (hsig : ∀ i j, I.signal i j = 0)
    (hpos : ∀ j, (∃ i, 0 < I.val i j) ∨ 0 < I.reserve j) (a : N) :
    ∃ (N' S' : Type) (_ : Fintype N') (_ : Fintype S') (eN : N ↪ N') (eS : S ↪ S')
      (I' : Instance N' S') (o : N'),
      I'.Valid ∧ (∀ i j, I'.signal i j = 0) ∧ o ∉ Set.range eN ∧ IsConservativeExt I I' eN eS ∧
      ∀ (m : N' → ℝ) (x : N' → S' → ℝ), I'.IsEquilibrium m x →
        LowOrHigh ε I.M (m (eN a)) →
        (m (eN a) = I.M → 1 ≤ m o ∧ m o ≤ 1 + 2 * ε) ∧
        (m (eN a) ≠ I.M → m o = I.M) := by sorry

end AutobidInapprox
