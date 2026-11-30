-- Prove2me | Theorems.hex_3d.hex_1d.Thm_QFairEx_theorem_4_14
-- name    : QFairEx.theorem_4_14
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-30T16:41:36.751941+00:00
-- url     : https://prove2.me/theorems/3d1d98b1-69c1-5d7d-ae4e-a4224659c7f7
-- title:
--   Theorem 4.14 — impossibility of fair exchange with a classical trusted party for unclonable states
-- statement:
--   **Theorem 4.14 (Impossibility for unclonable states).** Let $(\mathsf{Gen},\mathsf{Ver})$ satisfy Definition 4.13, with projective verification: $\mathsf{Ver}(\cdot,\ell)$ is the measurement $\{\Pi_\ell,I-\Pi_\ell\}$ with its post-measurement state, and $S_\ell=\mathrm{Im}(\Pi_\ell)$. Consider the computational setting of Section 4.1 with the communication schedule of Definition 4.1, and let the round bound $T=T(\kappa)\ge1$ be polynomial and public. No protocol in this setting is secure against fail-stop adversaries in the sense of Definition 4.3 for the family of public verification pairs specified by labels $\ell_0,\ell_1$ in the support of $\mathsf{Gen}$. No lower bound on the dimension of $S_\ell$ is required.
--
--   Formally: let $U$ be a family of unclonable states (`IsUnclonableFamily`: qpt $\mathsf{Gen}$ and $\mathsf{Ver}$, correctness and nondisturbance up to a negligible $\eta$, and negligible success of every non-uniform qpt adversary in producing two registers that both pass $\mathsf{Ver}(\cdot,\ell)$). Let $F$ be a protocol of the computational setting for inputs of $n(\kappa)$ qubits and labels of $L(\kappa)$ bits: the exchange parties and the auxiliary preparation are uniform polynomial-time quantum circuit families, the classical trusted party is a probabilistic polynomial-time machine, and $1\le T(\kappa)\le\mathrm{poly}(\kappa)$. Assume that $F$ is a valid protocol for every $\kappa$ and every pair of labels. Then $F$ is **not** secure against fail-stop adversaries: there is no negligible $\varepsilon$ such that, for every $\kappa$, all labels $\ell_0,\ell_1$ in the support of $\mathsf{Gen}(1^\kappa)$ and all valid pure inputs $|\psi_b\rangle\in S_{\ell_b}$,
--
--   - in the honest execution $\Pr[d_0=d_1=\mathsf{acc}]\ge1-\varepsilon(\kappa)$, and
--   - for each $b$ and each cut $t\in\{0,\dots,T\}$, when $P_{1-b}$ stops at cut $t$, the honest $P_b$ accepts with an output failing $\mathsf{Ver}(\cdot,\ell_{1-b})$ or rejects with an output failing $\mathsf{Ver}(\cdot,\ell_b)$ with probability at most $\varepsilon(\kappa)$.
--
--   Unlike Theorem 4.8, the statement needs neither exact-state recovery nor accepting subspaces of dimension at least two; it needs the computational assumption that unclonable states exist.
--
--   Differences from the source:
--   - encoding: "qpt" exchange parties and auxiliary preparation → uniform polynomial-time circuit families (`InvariantMoneySecurity.Decomposition.QPT`); "ppt" trusted party → polynomial-time string functions with polynomially many uniform coins; "non-uniform qpt adversary" → circuit families of polynomially bounded width and size. Reason: the paper names the classes without fixing a machine model.
--   - generalization: valid-state preservation is assumed only in the form "the honest party's output fails the corresponding verification with probability at most $\varepsilon$", which the paper's condition (support on the correct subspace with probability $1-\varepsilon_{\mathrm{val}}$, conditioned on the measurement outcomes) implies. Reason: this is the form used in the proof (events $\mathsf{VerFail}_p$, p.28), and it does not depend on which measurement record is conditioned on. The theorem is stated for the weaker security notion, so it is the stronger impossibility.
--   - encoding: the round number and the labels reach a party's step through its classical memory, initialized by the auxiliary preparation from the public labels; classical alphabets are fixed-length bit strings. Reason: no loss of generality, and it keeps every step a single circuit family indexed by $\kappa$.
--   - encoding: one negligible $\varepsilon$ for completeness and for all fixed cuts. Reason: a random cut is a mixture of fixed cuts and a non-uniform adversary can have its cut hard-wired (p.20).
-- source:
--   Chung, Lee, Raizes, Thyagarajan, Quantum Fair Exchange, STOC 2027 submission (manuscript of 2026-11-02, sha256 0099b883…), Theorem 4.14, p.27; Definition 4.13 (p.26), Definition 4.3 (p.20), §4.1 (pp.18–20)

import Mathlib
import Definitions.hex_0c.hex_53.Def_QFairEx_UnclonableStates

namespace QFairEx

theorem theorem_4_14 (U : UnclonableScheme) (hU : U.IsUnclonableFamily)
    (F : CompProtocol U.n U.L) (hF : F.Efficient)
    (hvalid : ∀ (κ : ℕ) (ℓ0 ℓ1 : InvariantMoneySecurity.Decomposition.Bits (U.L κ)),
      (F.protocol κ ℓ0 ℓ1).IsValid) :
    ¬ FailStopSecure U F := by sorry

end QFairEx
