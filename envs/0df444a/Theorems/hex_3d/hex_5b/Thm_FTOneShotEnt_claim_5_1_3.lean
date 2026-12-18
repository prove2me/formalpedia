-- Prove2me | Theorems.hex_3d.hex_5b.Thm_FTOneShotEnt_claim_5_1_3
-- name    : FTOneShotEnt.claim_5_1_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:41.681583+00:00
-- url     : https://prove2.me/theorems/3d5b2dd2-6c34-511f-a033-760476aea14b
-- title:
--   Claim 5.1.3 (proof of Lemma 5.1.2) — a layer error propagated through $k$ Clifford layers is local stochastic of strength $g^{\circ k}(p)$
-- statement:
--   Let $C=C_D\circ\cdots\circ C_1$ be a circuit of one- and two-qubit Clifford unitaries on $n$ qubits and $F\sim\mathcal N^{\mathsf P}_C(p)$. For $0\le k<D$ let $F_{D-k}$ be the $n$-qubit Pauli that $F$ places after layer $D-k$, and
--   $$F'_{D-k}=(C_D\cdots C_{D-k+1})\,F_{D-k}\,(C_D\cdots C_{D-k+1})^\dagger$$
--   the result of commuting it through the remaining $k$ layers (modulo phase). With $g(x)=\sqrt{2x}$, the random Pauli $F'_{D-k}$, regarded as a spacetime Pauli supported on a single layer of wires, is local stochastic of strength $g^{\circ k}(p)$.
--
--   This is the induction step of the error-propagation Lemma 5.1.2.
--
--   Differences from the source:
--   - encoding: random Pauli fault with Pr[W ⊆ supp F] ≤ p^|W|, p ∈ [0,1] → measurable fault-valued map on a probability space, inequality for every real p, 0 ≤ p ≤ 1 where the strength is quantified; reason: same random variables; for p ≥ 1 the inequality holds for every fault
--   - encoding: 1-indexed layers and wires → 0-indexed layers and wires (wire w is the paper's wire w+1); reason: relabelling only
--   - reading: F′_{D−k} interpreted as a spacetime Pauli with support after layer D−k → a random n-qubit Pauli string, local stochastic as a single-layer fault; reason: the strength of a fault supported on one layer depends only on its n-qubit support
--   - encoding: 0 < k (implicit in the induction) → 0 ≤ k < D; reason: k = 0 is the identity case g^{∘0}(p) = p
-- source:
--   arXiv:2604.05870v1, Claim 5.1.3 (proof of Lemma 5.1.2), p. 40

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits
import Definitions.hex_e0.hex_76.Def_FTOneShotEnt_Noise
import Definitions.hex_fa.hex_9d.Def_FTOneShotEnt_Moves
open MeasureTheory

namespace FTOneShotEnt

/-- Claim 5.1.3 (proof of Lemma 5.1.2, arXiv:2604.05870v1, p. 40): let `C = C_D ∘ ⋯ ∘ C_1` be a
circuit of one- and two-qubit Clifford unitaries and `F` local stochastic Pauli noise of strength
`p` on `C`. For `k < D`, let `F_{D−k}` be the `n`-qubit Pauli of `F` after layer `D−k` and
`F'_{D−k} = (C_D ⋯ C_{D−k+1}) F_{D−k} (C_D ⋯ C_{D−k+1})†` the result of commuting it to the end of
the circuit. Then `F'_{D−k}` (a random `n`-qubit Pauli, i.e. a spacetime Pauli supported on one
layer of wires) is local stochastic of strength `g^{∘k}(p)`, `g(x) = √(2x)`. -/
theorem claim_5_1_3 {V : Type*} [Fintype V] [DecidableEq V] (C : Circuit V)
    (hC : C.IsUnitaryClifford) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Ω → Fault C.depth V)
    (hF : IsLocalStochastic μ F p) (k : ℕ) (hk : k < C.depth) :
    IsLocalStochasticString μ
      (fun ω => conjPauli (C.unitaryAfter (C.depth - 1 - k)) (F ω ⟨C.depth - 1 - k, by omega⟩))
      ((fun x : ℝ => Real.sqrt (2 * x))^[k] p) := by sorry

end FTOneShotEnt
