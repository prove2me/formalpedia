-- Prove2me | Theorems.hex_0d.hex_a4.Thm_InfoCausalityGW_lemma_2
-- name    : InfoCausalityGW.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:12.996428+00:00
-- url     : https://prove2.me/theorems/0da4c2b5-cf32-52a4-b05d-b9cdbdf9a152
-- title:
--   Lemma 2 — subadditivity over the ghosts (32)-(33)
-- statement:
--   Let $Q_B$ be a symmetric non-signalling $B$-side extension of $P$ (Definition 1) with ghosts $\tilde B=(B_0,\dots,B_n)$. For any deterministic single-copy protocol on a database of $n+1$ correlated entries, the state after the message satisfies
--   $$H_+(R|M',\tilde B)\le\sum_{i=0}^nH_+(R_i|M',B)\quad(32),\qquad H_+(R|M',\tilde B)\le\sum_{i=0}^nH(R_i|R_{<i},M',G_i)\quad(33),$$
--   with $B$ Bob's elementary system and $G_i=f_G(i,m',b)$ his guess for question $i$ (input $f_Y(i,m')$).
--
--   Differences from the source:
--   - generalization: P ∈ GW_n (both extensions Q_A, Q_B) → any symmetric non-signalling B-side extension Q_B of P; Q_A not required; reason: the proof uses only Q_B; every P ∈ GW_n has one
--   - encoding: H_+(R_i | M′, B) for Bob's system B → HplusBob: H_+ of the classical-boxworld state ω_{r_i,m′}(b|y) = Σ_{r: r_i} Σ_a p(r) p(m′|r,a) p(a,b|x_r,y); reason: this is the reduced state of (24) on (R_i, M′, B_0), and B_0's conditional states are those of P
--   - encoding: R_{<s} = (R_0, …, R_{s−1}) → prefixOf r s: the database vector with the entries of index ≥ s erased; reason: in bijection with (R_0, …, R_{s−1}); same entropies
--   - encoding: I(R_s : G_s) := I(R_s : G | S = s), S uniform and independent → each term computed in the law of Bob's question s; reason: the paper's definition; the law of S plays no role
--   - generalization: the (m, m, d, d) Bell scenario (p. 2; restricted "for ease of presentation", p. 3) → any finite scenario (IA, IB, OA, OB), allowing mA ≠ mB and dA ≠ dB; reason: specializes to the source with IA = IB = Fin m, OA = OB = Fin d; the paper notes the results should hold in every (mA, mB, dA, dB) scenario (p. 3)
--   - encoding: a Bell scenario with inputs [m] and outputs [d] → arbitrary finite types IA, IB, OA, OB, each nonempty (Nonempty instances); reason: [m], [d] with m, d ≥ 1; a scenario without inputs or outputs has no measurements; only these empty degenerate scenarios are excluded
--   - encoding: Shannon entropies and mutual informations (base unspecified) → base-2 logarithms (published FuchsVdGraaf.entropy); reason: every inequality of the statement is homogeneous in the logarithm; same instances
-- source:
--   arXiv:2610.06604v1, Lemma 2, p. 7

import Mathlib
import Definitions.hex_1c.hex_f7.Def_InfoCausalityGW_Boxworld

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Lemma 2** (arXiv:2610.06604v1, Eqs. (32)–(33), p. 7). Let `QB` be a symmetric
non-signalling `B`-side extension of `P` (Definition 1) with ghosts `B̃ = (B_0, …, B_n)`. For any
deterministic single-copy protocol on a database of `n + 1` correlated entries, the state after
the message satisfies `H+(R | M', B̃) ≤ ∑_{i=0}^n H+(R_i | M', B)` (32) and
`H+(R | M', B̃) ≤ ∑_{i=0}^n H(R_i | R_{<i}, M', G_i)` (33), `G_i` Bob's guess for question `i`. -/
theorem lemma_2 {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
    [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB]
    (n k d' : ℕ) (P : Behavior IA IB OA OB) (QB : ExtBehavior n IB IA OB OA)
    (hQB : IsSymNSExtension QB P.swap)
    (pR : (Fin (n + 1) → Fin k) → ℝ) (hpR : IsProbVec pR)
    (π : SingleProtocol (n + 1) k d' IA IB OA OB) (hπ : π.IsValid) :
    HplusGhost pR π QB ≤ ∑ i, HplusBob P pR π i ∧
    HplusGhost pR π QB ≤ ∑ i : Fin (n + 1),
      condEnt (singleLaw P pR π i) (fun ω => ω.1 i)
        (fun ω => (prefixOf ω.1 i, ω.2.2.2, π.fG i ω.2.2.2 ω.2.2.1)) := by sorry

end InfoCausalityGW
