-- Prove2me | Theorems.hex_1f.hex_b0.Thm_HiddenCodeSampling_eq_75
-- name    : HiddenCodeSampling.eq_75
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:36.358493+00:00
-- url     : https://prove2.me/theorems/1fb043e9-f015-55e6-b1a3-78be4a41ebbc
-- title:
--   Eq. (74)-(75) — measuring $M$ leaves $Z^{a(b)}|+\rangle^{\otimes|R|}$ on $R$
-- statement:
--   Let $G$ be the $L\times L$ square torus with $L\ge3$, $|V|=L^2$, $n=2L^2$, with measured edges $M$ (all vertical edges and the horizontal edges of row $0$) and retained edges $R$ (the horizontal edges of rows $1,\dots,L-1$). Then:
--
--   1. (74) the cycle-code state expands over the cuts as
--   $$
--   |C_Z\rangle=2^{-(|V|-1)/2}\sum_{c\in\mathrm{Cut}(G)}Z^c|+\rangle^{\otimes n};
--   $$
--   2. two cuts that agree on $M$ are equal;
--   3. for every possible $X$-measurement outcome $b$ on $M$ (the restriction to $M$ of some cut) and every start vertex $v_0$, there is exactly one vertex labelling with $v_0\mapsto0$ in which each measured edge joins equal labels if $b_e=+$ and different labels if $b_e=-$; the cut $c(b)$ of this labelling (the edges with differently labelled endpoints) is a cut, it is the unique cut restricting to $b$ on $M$, and with $a(b)$ the indicator of the retained edges in $c(b)$,
--   $$
--   \langle b_X|_M\,|C_Z\rangle=2^{-(|V|-1)/2}\,Z^{a(b)}|+\rangle_R^{\otimes|R|}. \qquad (75)
--   $$
--
--   Thus after measuring $M$ the retained qubits are independent plus states up to a known $Z$ correction; this is the first step of the worst-case hardness argument of Section 4.2.1.
--
--   Differences from the source:
--   - reading: 'a possible X-measurement outcome b' → $b$ is the restriction to $M$ of some cut; reason: exactly the outcomes of nonzero probability; for any other $b$ the left side of (75) is $0$ and no cut is determined
--   - generalization: 'give one vertex label 0' → any start vertex $v_0$; reason: every choice of the vertex is covered
--   - reading: the square torus as a simple graph (Section 2.2) → $L\ge3$; reason: the $L\times L$ torus is simple exactly when $L\ge3$
--   - encoding: states and bras in the $X$ basis → real computational-basis amplitudes; $\langle b_X|_M$ as the product of $\langle\pm|=2^{-1/2}(\langle0|\pm\langle1|)$ contracted against the measured qubits; reason: all amplitudes involved are real; the same vectors
-- source:
--   Deshpande, Fefferman, Ghosh, Gullans, Hangleiter, Efficiently verifiable quantum advantage using error correction, arXiv:2510.05262v2, Appendix A.1, p. 37 (PDF 37), Eq. (74)-(75); Figure 4 and Eq. (38), p. 17

import Mathlib
import Definitions.hex_3b.hex_6c.Def_HiddenCodeSampling_CoherentNoise

namespace HiddenCodeSampling

open Classical in
/-- **Eq. (74)–(75)** (arXiv:2510.05262v2, Appendix A.1, p. 37). On the `L × L` square torus
(`L ≥ 3`), with `M` the vertical edges and the horizontal edges of row `0` and `R` the horizontal
edges of rows `1, …, L−1`:

1. (74) `|C_Z⟩ = 2^{−(|V|−1)/2} ∑_{c ∈ Cut(G)} Z^c|+⟩^{⊗n}`, `|V| = L²`;
2. a cut is determined by its restriction to `M`;
3. for every possible `X`-measurement outcome `b` on `M` (the restriction of some cut) and every
   start vertex `v₀`, there is exactly one labelling with `v₀ ↦ 0` in which every measured edge joins
   equal labels on outcome `+` and different labels on `−`; its cut is the unique cut restricting
   to `b`; and with `a(b)` the indicator of the retained edges of that cut,
   (75) `⟨b_X|_M |C_Z⟩ = 2^{−(|V|−1)/2} Z^{a(b)} |+⟩_R^{⊗|R|}`. -/
theorem eq_75 (L : ℕ) (hL : 3 ≤ L) :
    (∀ v : TEdge L → ZMod 2,
      codeStateAmp L v = ((Real.sqrt 2)⁻¹) ^ (L ^ 2 - 1) * ∑ c ∈ cutWords L, zPlusAmp c v) ∧
    (∀ c ∈ cutSpace L, ∀ c' ∈ cutSpace L, (∀ e : TEdge L, IsMeasured e → c e = c' e) → c = c') ∧
    (∀ (v₀ : TVertex L) (b : {e : TEdge L // IsMeasured e} → ZMod 2),
      (∃ c ∈ cutSpace L, ∀ (e : TEdge L) (h : IsMeasured e), c e = b ⟨e, h⟩) →
      (∃! lab : TVertex L → ZMod 2, IsOutcomeLabelling v₀ b lab) ∧
      ∀ lab : TVertex L → ZMod 2, IsOutcomeLabelling v₀ b lab →
        cutOfLabels lab ∈ cutSpace L ∧
        (∀ c ∈ cutSpace L, (∀ (e : TEdge L) (h : IsMeasured e), c e = b ⟨e, h⟩) →
          c = cutOfLabels lab) ∧
        ∀ w : {e : TEdge L // IsRetained e} → ZMod 2,
          xMeasureContract b (codeStateAmp L) w =
            ((Real.sqrt 2)⁻¹) ^ (L ^ 2 - 1) *
              (chi (∑ e, cutOfLabels lab e.1 * w e) *
                ((Real.sqrt 2)⁻¹) ^ Fintype.card {e : TEdge L // IsRetained e})) := by sorry

end HiddenCodeSampling
