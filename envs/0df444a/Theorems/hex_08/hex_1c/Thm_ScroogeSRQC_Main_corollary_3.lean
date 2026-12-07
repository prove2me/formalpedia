-- Prove2me | Theorems.hex_08.hex_1c.Thm_ScroogeSRQC_Main_corollary_3
-- name    : ScroogeSRQC.Main.corollary_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:25.167038+00:00
-- url     : https://prove2.me/theorems/081c051d-61fd-5204-ac11-0ae34fea11d6
-- title:
--   Corollary 3 (corrected: for grids of side $\ge N_0$) — after tracing out a hole, Z-type stabilizers decompose into stabilizers of column width $\le2b\log_2n+1$
-- statement:
--   **Corollary 3.** Let $a,b\ge1$ and let $d$ be a depth. **Good** circuits, column width $\mathrm{cw}$, holes ($\lceil a\log_2n\rceil\times1$ strips on which a Pauli is the identity) and column-wise decomposability are as in Appendix C 3. There is $N_0$ such that for every grid with $\sqrt n\ge N_0$, every Good depth-$d$ 2D brickwork Clifford circuit with output state $|\psi\rangle$, and every region $H$ of dimension $\lceil a\log_2n\rceil\times1$, with $\rho=\operatorname{tr}_H(|\psi\rangle\langle\psi|)$: every non-identity Z-type stabilizer $P'$ of $\rho$ can be decomposed as
--   $$P'=\prod_{j=1}^{r'}Q'_j,\tag{C55}$$
--   where $r'\le\mathrm{cw}(P')$ and each $Q'_j$ is a Z-type stabilizer of $\rho$ with column width at most $2b\log_2n+1$.
--
--   Tracing out a few qubits therefore destroys all column-wise indecomposable stabilizers: the global correlations of the output distribution are fragile to local noise.
--
--   Differences from the source:
--   - correction: every √n × √n grid → grids of side m ≥ N₀(a, b, d); reason: the proof (PDF p. 45) uses that A1 ∪ B1 and A2 ∪ B2 are lightcone separated ('since A1 and A2 are lightcone separated', 'By lightcone cancellation'), which needs dist(A1, A2) ≥ √n/3 to exceed 2b log₂ n plus the lightcone width of depth d, true only for n large; the appendix is asymptotic ('constant-depth', '1 − 1/poly(n)'); excluded cases: grids of side below N₀(a, b, d)
--   - reading: Good: all Scrooge-Hypothesis events and the Corollary 1 events for every tripartition in T occur (PDF p. 45) → the property the proof uses: for every (A1, A2) ∈ T, a Z-type Pauli on A1 stabilizing up to sign the post-measurement state for every outcome of positive probability on [n] \ (A1 ∪ A2) stabilizes up to sign ρ_{A1} for at least one such outcome; reason: the paper's definition mixes probabilities over circuits and outcomes; this is the consequence its proof invokes ('Since U is Good, …'); one outcome suffices for the proof and is implied by any reading in which the Corollary 1 event occurs for some outcome
--   - generalization: constant-depth 2D random Clifford circuits of depth d > d* → every depth d and every circuit with Clifford gates that is Good; reason: Good is the only property of the circuit the proof uses; random circuits above d* are instances
--   - encoding: strips of a log₂ n × 1 qubits, L = columns 1..√n/2 → strips of ⌈a log₂ n⌉ × 1 qubits, L = columns c with c ≤ √n/2, other thresholds compared as real numbers; reason: a strip has an integer height; the remaining comparisons are unchanged
--   - encoding: column width of a Pauli on [n] \ H → column width of its extension by the identity on H; reason: same columns
-- source:
--   Y. Liu, M. McGinley, T. Schuster, D. Gosset, Conditional dependence and Scrooge ensembles in shallow random quantum circuits, arXiv:2608.12255v1, Appendix C 3, PDF p. 46, Corollary 3, Eq. (C55)

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_17.hex_17.Def_ScroogeSRQC_Main_Basic
import Definitions.hex_fa.hex_c0.Def_ScroogeSRQC_Main_Stabilizer
import Definitions.hex_ae.hex_88.Def_ScroogeSRQC_Main_Circuit
import Definitions.hex_f6.hex_14.Def_ScroogeSRQC_Main_Algorithm1
import Definitions.hex_a0.hex_30.Def_ScroogeSRQC_Main_CliffordStructure

noncomputable section

namespace ScroogeSRQC.Main

open Matrix

/-- **Corollary 3** (arXiv:2608.12255v1, Appendix C 3, PDF p. 46, Eq. (C55); corrected: for grids
of side at least `N₀(a, b, d)`). For constants `a, b ≥ 1` and depth `d` there is `N₀` such that,
for every `m ≥ N₀`, every Good depth-`d` 2D brickwork circuit with Clifford gates on the `m × m`
grid, and every hole `H` (a strip of `⌈a log₂ n⌉ × 1` qubits), every non-identity Z-type
stabilizer `P'` of `ρ = tr_H(|ψ⟩⟨ψ|)` decomposes as `P' = Π_{j=1}^{r'} Q'_j` with `r' ≤ cw(P')`
and each `Q'_j` a Z-type stabilizer of `ρ` of column width at most `2b log₂ n + 1`. -/
theorem corollary_3 (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (d : ℕ) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ g : Gates m d,
      (∀ i, IsClifford (g i : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)) → Good a b g →
      ∀ H : Finset (GQ m), IsStrip (stripHeight a m) H →
        let ρ := reduce (Finset.univ \ H) (proj (outState g))
        ∀ (s : Bool) (z : ↥(Finset.univ \ H) → Bool), zPauli s z * ρ = ρ → zPauli s z ≠ 1 →
          ∃ l : List (Bool × (↥(Finset.univ \ H) → Bool)), l ≠ [] ∧
            l.length ≤ colWidth (extendZ (Finset.univ \ H) z) ∧
            (∀ q ∈ l, zPauli q.1 q.2 * ρ = ρ ∧
              (colWidth (extendZ (Finset.univ \ H) q.2) : ℝ) ≤ 2 * b * log2n m + 1) ∧
            zPauli s z = (l.map (fun q => zPauli q.1 q.2)).prod := by sorry

end ScroogeSRQC.Main
