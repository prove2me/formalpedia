-- Prove2me | Theorems.hex_11.hex_89.Thm_SpatialHalfspace_FullLabels_star_protocol
-- name    : SpatialHalfspace.FullLabels.star_protocol
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:22:02.565009+00:00
-- url     : https://prove2.me/theorems/118903bb-5405-52eb-9291-cd002ebb514f
-- title:
--   Fixed-schedule star protocols are legal
-- statement:
--   This lemma packages the fixed-schedule protocols used in the upper bound (Theorem 5.1, proof in Appendix B.3 of the source): "each nonroot terminal sends its reports to the root on a fixed schedule", and "the fixed sample count, report lengths, and communication schedule give a legal protocol under Definition 2.2".
--
--   Let $G$ be a $p$-dimensional substrate (Definition 2.1) for a finite terminal set $U$ whose root $r_\star$ is not a terminal and is adjacent to every terminal $\iota(u)$. Fix a report length $L$, report maps $\mathrm{msg}_u:\mathrm{Inp}\to\{0,1\}^L$ and a decoder $\mathrm{dec}:(\{0,1\}^L)^U\to\mathrm{Out}$. Then there is a protocol $\Pi$ on $G$ in which every terminal $u$ sends the $L$ bits of $\mathrm{msg}_u(x_u)$ to the root in rounds $0,\dots,L-1$ and every vertex halts at round $L$, such that:
--
--   1. the root's output is $\mathrm{dec}\bigl((\mathrm{msg}_u(x_u))_{u\in U}\bigr)$ on every execution;
--   2. $\Pi$ is legal (Definition 2.2) for every input law $\nu$;
--   3. its edge transcripts are measurable whenever every $\mathrm{msg}_u$ is measurable;
--   4. for every probability law $\nu$ of the inputs,
--   $$\mathrm{BM}_G(\Pi;\nu)\le L\sum_{f\in E_G}\ell_f ;$$
--   5. the transmitted symbols, and the send, halt, finalization and output rules, depend on the local inputs only through the reports $\mathrm{msg}_u(\cdot)$.
-- source:
--   V. Yang, Spatial Communication Complexity of Agnostic Halfspace Learning, STOC 2027 submission #119, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/119.pdf, pp. 6 (Def. 2.2-2.3) and 16-17 (App. B.3, proof of Theorem 5.1)

import Definitions.hex_7e.hex_8e.Def_SpatialHalfspace_FullLabels_Protocol

open MeasureTheory
open scoped ENNReal

namespace SpatialHalfspace.FullLabels

/-- Fixed-schedule star protocols (the protocol class used in the upper bound, Theorem 5.1 /
App. B, p. 16). On a substrate whose root is not a terminal and is adjacent to every terminal,
let each terminal `u` send the fixed-length report `msg u (x u) ∈ {0,1}^L` to the root in rounds
`0, …, L − 1`, let every vertex halt at round `L`, and let the root output `dec` of the received
reports. Such a protocol exists; its root output is `dec (u ↦ msg u (x u))`; it is legal for every
input law; its transcripts are measurable when the reports are; its bit-meter cost is at most
`L ∑_f ℓ_f`; its symbols depend on the inputs only through the reports; and its local operations
use the input only through the reports. -/
theorem star_protocol {p : ℕ} {U : Type} [Fintype U] (S : Substrate p U)
    (hroot : ∀ u, S.ι u ≠ S.root) (hadj : ∀ u, S.graph.Adj (S.ι u) S.root)
    {Inp Out : Type} [MeasurableSpace Inp] (L : ℕ) (msg : U → Inp → (Fin L → Bool))
    (dec : (U → Fin L → Bool) → Out) :
    ∃ Pr : Protocol S Inp Out,
      (∀ x R, Pr.rootOutput x R = dec fun u => msg u (x u)) ∧
      (∀ ν : Measure (U → Inp), Pr.Legal ν) ∧
      ((∀ u, Measurable (msg u)) → Pr.MeasurableTranscripts) ∧
      (∀ ν : Measure (U → Inp), IsProbabilityMeasure ν →
        Pr.BM ν ≤ (L : ℝ≥0∞) * ∑ e, ENNReal.ofReal (S.edgeLength e)) ∧
      (∀ x x' R, (∀ u, msg u (x u) = msg u (x' u)) →
        ∀ w v k, Pr.sym x R w v k = Pr.sym x' R w v k) ∧
      (∀ v w k R hist i i', (∀ u, msg u i = msg u i') →
        Pr.send v w k (some i) R hist = Pr.send v w k (some i') R hist) ∧
      (∀ v k R hist i i', Pr.halt v k i R hist = Pr.halt v k i' R hist) ∧
      (∀ v R hist i i', Pr.finish v i R hist = Pr.finish v i' R hist) ∧
      (∀ R st i i', Pr.output (i, R, st) = Pr.output (i', R, st)) := by sorry

end SpatialHalfspace.FullLabels
