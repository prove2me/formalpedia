-- Prove2me | Theorems.hex_1b.hex_a4.Thm_BPQMLDPC_theorem_35
-- name    : BPQMLDPC.theorem_35
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:28:25.152+00:00
-- url     : https://prove2.me/theorems/1ba4caf0-7729-5db9-aa5a-4f27502c4323
-- title:
--   Theorem 35 — vanishing block-error probability for irregular ensembles with linear minimum distance (corrected: no degree-one check nodes)
-- statement:
--   Let $q$ be prime and $L,P$ finitely supported node-perspective degree distributions without check nodes of degree one ($P_1=0$), with edge perspectives $\eta,\gamma$ and $d_\eta\ge3$. Assume the ensemble has linear minimum distance with high probability: there is $\zeta>0$ with $\mathbb P\{d_{\min}(C_N)<\zeta N\}\to0$ along admissible $N$. Let $\tau>1/\log(d_\eta-1)$ and $\ell(N)=\lfloor\tau\log\log N\rfloor$. If $W\in\mathrm{Reg}_{\rm BPQM}(\gamma,\eta)$, then for the decoder of Section 4 (any choice of outgoing edges and decoding order)
--   $$\lim_{N\to\infty}P^{L,P}_{\rm block}(N,W)=0,$$
--   the limit along the admissible blocklengths of $E_N(L,P)$.
--
--   Differences from the source:
--   - encoding: q prime, [q] identified with F_q → q : ℕ with `q.Prime`, symbols in `ZMod q`; reason: the paper's standing assumption (Section 2.1, p. 5); same instances
--   - encoding: W a symmetric q-ary PSC → the canonical PSC `canonState λ` on ℂ^q for an admissible eigen list λ (λ_j ≥ 0, Σλ_j = q); reason: every symmetric PSC is isometrically equivalent to its canonical form (Lemma 7 of [18], p. 6), the decoder acts on canonical outputs (Section 3.3), and λ ranges over all eigen lists
--   - encoding: finite-support degree distributions → finitely supported `ℕ →₀ ℝ`, nonnegative, summing to one, no mass at degree 0 (`IsDegDist`); reason: L(x) = Σ_{i≥1} L_i x^i with L(1) = 1 (p. 31); every edge-perspective η arises from some L
--   - correction: finite-support P with P(x) = Σ_{j≥1} P_j x^j (degree-one check nodes allowed) → the hypothesis P_1 = 0 is added; reason: a degree-one check has no incoming message: the operational BPQM circuit of Section 3.3 applies U^⊞ to the systems of a check's child edges (p. 15) and has no operation for it, while the tree channel of p. 18 (q^{−(j−2)} with j = 1) credits it with the exact knowledge c = 0, so P^{L,γ,η}_err does not describe the decoder when P_1 > 0; the p. 18 recursion itself presumes check degree ≥ 2 (it counts q^{j−2} admissible tuples, and for j = 1 its output q·1{c = 0} is not a CQ channel). Excluded: ensembles with degree-one check nodes, whose codes have a coordinate fixed to 0 by a single check
--   - reading: the ensemble has linear minimum distance with high probability → ∃ ζ > 0 with P{d_min(C_N) < ⌈ζ N⌉} → 0 along admissible N; reason: the form of Eq. (21) for the regular ensemble, which is how the proof uses it (p. 35); d_min < ζN ⟺ d_min < ⌈ζN⌉ for integer d_min
--   - reading: lim_{N→∞} along blocklengths for which the prescribed node counts are integral → limit along `admFilterIrr L P` (N L_i, m = N L′(1)/P′(1) and m P_j integers); reason: p. 31
--   - encoding: ℓ(N) = ⌊τ log log N⌋ → `depthLL τ N = ⌊τ · Real.log (Real.log N)⌋₊`; reason: natural logarithm as in the proof (p. 30); Nat.floor gives 0 where τ log log N < 0, which only affects finitely many N
--   - generalization: the decoder fixes one outgoing edge e_i per variable node and an (arbitrary) order of G_ℓ → the statement holds for every choice rule `out`, `ord` given as functions of the Tanner graph (socket matching), separately for each N; reason: the paper leaves both choices free ('fix one outgoing edge', 'an arbitrary ordering', pp. 20, 29); each fixed choice is an instance
--   - reading: P(C_N, W) = P{ĉ ≠ c | C_N} → 1 − 1{H_{B_ℓ} has full column rank}·Tr(K_c ρ_c K_c†), maximized over codewords c; reason: the decoder returns c exactly when every stage-1 estimate is correct and H_B c_B = −H_G ĉ_G has a unique solution (p. 20); a stage-2 system without a unique solution is counted as an error
--   - generalization: P(C_N, W) for the transmitted codeword (the same for every codeword, Section 4.4) → maximum over all codewords of C_N; reason: by codeword independence the maximum equals the value at any codeword, so the statement specializes to the source
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Theorem 35, p. 35

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels
import Definitions.hex_52.hex_e4.Def_BPQMLDPC_Trees
import Definitions.hex_e2.hex_a0.Def_BPQMLDPC_Circuit
import Definitions.hex_55.hex_24.Def_BPQMLDPC_Decoder
import Definitions.hex_41.hex_90.Def_BPQMLDPC_Ensembles

namespace BPQMLDPC

open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

/-- arXiv:2609.05857v2, Theorem 35 (Vanishing block-error probability for irregular ensembles),
p. 35: for a q-ary irregular LDPC ensemble with finite-support degree distributions `L, P`,
`d_η ≥ 3`, linear minimum distance with high probability, `ℓ(N) = ⌊τ log log N⌋` with
`τ > 1/log(d_η − 1)` and `W ∈ Reg_BPQM(γ, η)`, the decoder of Section 4 satisfies
`lim_{N→∞} P^{L,P}_block(N, W) = 0` (along admissible blocklengths), for every choice of outgoing
edges and decoding order.

Corrected statement: the hypothesis `hP1 : P 1 = 0` excludes check nodes of degree one. Such a
check has no incoming message, so the operational BPQM circuit of Section 3.3 (which applies `U^⊞`
to the systems of a check's child edges, p. 15) has no operation for it, while the tree channel of
p. 18 credits it with the exact knowledge `c = 0`; the decoder of Section 4 is therefore not the
object analysed by `P^{L,γ,η}_err` when `P_1 > 0`. -/
theorem theorem_35 {q : ℕ} [NeZero q] (hq : q.Prime) (L P : ℕ →₀ ℝ) (hL : IsDegDist L)
    (hP : IsDegDist P) (hP1 : P 1 = 0) (hd : 3 ≤ minDeg (edgeDist L))
    (hdist : ∃ ζ : ℝ, 0 < ζ ∧ Tendsto (fun N : ℕ => irrProb (q := q) (L := L) (P := P) (N := N) (fun d σ a =>
        dmin (codeOf (pcm (irrTanner d σ) a)) < ((⌈ζ * (N : ℝ)⌉₊ : ℕ) : ℕ∞))) (admFilterIrr L P) (𝓝 0))
    (τ : ℝ) (hτ : 1 / Real.log ((minDeg (edgeDist L) : ℝ) - 1) < τ)
    (lam : ZMod q → ℝ) (hlam : IsEigenListVec lam)
    (hreg : RegBPQMIrr (edgeDist L) (edgeDist P) (canonState lam))
    (out : (N : ℕ) → (d : DegAssign L P N) → IrrMatch d → (i : Fin N) → Fin (d.1.1 i).val)
    (ord : (N : ℕ) → (d : DegAssign L P N) → IrrMatch d → Equiv.Perm (Fin N)) :
    Tendsto (fun N => PblockIrr lam L P (depthLL τ N) N (out N) (ord N)) (admFilterIrr L P)
      (𝓝 0) := by sorry

end BPQMLDPC
