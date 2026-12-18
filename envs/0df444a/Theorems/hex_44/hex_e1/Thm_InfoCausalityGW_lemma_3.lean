-- Prove2me | Theorems.hex_44.hex_e1.Thm_InfoCausalityGW_lemma_3
-- name    : InfoCausalityGW.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:35.211627+00:00
-- url     : https://prove2.me/theorems/44e1d697-3feb-501c-83bd-2ca7dacbc77c
-- title:
--   Lemma 3 — auxiliary distribution Q(r, m′, b_tot) with I_Q(R : M′, B_tot) ≤ I(R, A : M′)
-- statement:
--   Let $P$ satisfy the hypotheses of Theorem 2. For every database distribution and every deterministic adaptive protocol using $c\ge1$ independent copies of $P$ there is a distribution $Q(r,m',\mathbf b_{tot})$, independent of $s$, with the original marginal on $(R,M')$, such that $I_Q(R:M',B_{tot})\le I(R,A:M')$ (62). Moreover, for every $s$ there is a deterministic function $F_s$ such that $\tilde G_s=F_s(M',B_{tot})$ has the same joint distribution with $(R,M')$ as $G_s$. Here $\mathbf b_{tot}=(b_{j|y})$ has one entry per copy $j$ and Bob input $y$.
--
--   Differences from the source:
--   - encoding: deterministic adaptive protocol (Eqs. (19)-(20), (61)) with channel p(m'|r,a) → DetProtocol: decision trees (list of past outcomes ↦ next box and input) for Alice (per r) and Bob (per s, m'), each box measured once, guess f_G(s, m', b), stochastic chan r a m'; law (61); right side computed in Alice's side law p(r) p(m'|r,a) ∏ pA(a_j|x_j); reason: Eq. (20) choices are functions of the outcomes so far; measuring an unused box and ignoring it is no restriction; Alice's side law is the marginal of (61) for non-signalling boxes
--   - generalization: the (m, m, d, d) Bell scenario (p. 2; restricted "for ease of presentation", p. 3) → any finite scenario (IA, IB, OA, OB), allowing mA ≠ mB and dA ≠ dB; reason: specializes to the source with IA = IB = Fin m, OA = OB = Fin d; the paper notes the results should hold in every (mA, mB, dA, dB) scenario (p. 3)
--   - encoding: a Bell scenario with inputs [m] and outputs [d] → arbitrary finite types IA, IB, OA, OB, each nonempty (Nonempty instances); reason: [m], [d] with m, d ≥ 1; a scenario without inputs or outputs has no measurements; only these empty degenerate scenarios are excluded
--   - encoding: Shannon entropies and mutual informations (base unspecified) → base-2 logarithms (published FuchsVdGraaf.entropy); reason: every inequality of the statement is homogeneous in the logarithm; same instances
--   - encoding: marginals pA(a|x), pB(b|y) → margA / margB: averages over the other party's input of the summed table; reason: equal to the marginals for non-signalling behaviours, the only ones the statement uses
--   - encoding: D_KL(q‖p) = Σ q log(q/p) → klDiv with log₂ and the convention log(x/0) read as 0; reason: used only where supp q ⊆ supp p, where it is the divergence; homogeneous in the base
-- source:
--   arXiv:2610.06604v1, Lemma 3, p. 10

import Mathlib
import Definitions.hex_4e.hex_93.Def_InfoCausalityGW_Contraction
import Definitions.hex_fc.hex_1a.Def_InfoCausalityGW_IC

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Lemma 3** (arXiv:2610.06604v1, pp. 10–11). Let `P` satisfy the hypotheses of Theorem 2. For
every database law and every deterministic adaptive protocol using `c ≥ 1` independent copies of
`P` there is a distribution `Q(r, m', b_tot)`, independent of `s`, with the original marginal on
`(R, M')`, such that `I_Q(R : M', B_tot) ≤ I(R, A : M')` (62); moreover for every `s` there is a
deterministic `F_s` such that `G̃_s = F_s(M', B_tot)` has the same joint law with `(R, M')` as
`G_s`. Here `b_tot = (b_{j|y})_{j,y}` has one entry per copy `j` and Bob input `y`. -/
theorem lemma_3 {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
    [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB]
    (P : Behavior IA IB OA OB) (hP : ContractionCriterion P)
    (n k c d' : ℕ) (hc : 1 ≤ c) (pR : (Fin n → Fin k) → ℝ) (hpR : IsProbVec pR)
    (π : DetProtocol n k c d' IA IB OA OB) (hπ : π.IsValid) :
    ∃ Q : (Fin n → Fin k) × Fin d' × (Fin c → IB → OB) → ℝ, IsProbVec Q ∧
      law Q (fun t => (t.1, t.2.1)) =
        law (detAliceLaw (fun _ => P) pR π) (fun t => (t.1, t.2.2)) ∧
      mi Q (fun t => t.1) (fun t => t.2) ≤ detRHS (fun _ => P) pR π ∧
      ∀ s : Fin n, ∃ F : Fin d' → (Fin c → IB → OB) → Fin k,
        law Q (fun t => (t.1, t.2.1, F t.2.1 t.2.2)) =
          law (detLaw (fun _ => P) pR π s) (fun ω => (ω.1, ω.2.2.2, π.guess s ω.2.2.2 ω.2.2.1)) := by sorry

end InfoCausalityGW
