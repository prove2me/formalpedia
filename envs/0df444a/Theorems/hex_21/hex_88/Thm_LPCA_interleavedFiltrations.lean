-- Prove2me | Theorems.hex_21.hex_88.Thm_LPCA_interleavedFiltrations
-- name    : LPCA.interleavedFiltrations
-- status  : Proved
-- author  : @kaiyue
-- created : 2026-12-15T00:53:18.209395+00:00
-- url     : https://prove2.me/theorems/21886787-2ff4-5fdb-8ad1-5535d3cff4e5
-- title:
--   Lemma 3.14 — Interleaved filtrations: sublevel complexes, deletions and vertex links of δ-close monotone functions are δ-interleaved
-- statement:
--   Let $V$ be a finite type with decidable equality, and let $K$ be a finite simplicial complex on $V$, i.e. a finite downward-closed family of finite subsets of $V$ (`LPCA.Complex`); singletons need not be faces. Let $f,g:\{\text{finite subsets of }V\}\to\mathbb R$ be monotone on $K$: $f(\tau)\le f(\sigma)$ whenever $\sigma\in K$ and $\tau\subseteq\sigma$, and likewise for $g$ (`FiltrationMonotone`). For $r\in\mathbb R$ let
--   $$K^r_f=\{\sigma\in K : f(\sigma)\le r\}$$
--   be the sublevel subcomplex (`level K f hf r`), and put
--   $$\delta=\max\Bigl(\{0\}\cup\{\,|f(\sigma)-g(\sigma)| : \sigma\in K\,\}\Bigr)\qquad(\texttt{filtrationDiscrepancy } K\ f\ g),$$
--   which equals $\|f-g\|_\infty=\sup_{\sigma\in K}|f(\sigma)-g(\sigma)|$ whenever $K$ is not the void complex (has at least one face).
--
--   For a complex $L$ on $V$ and a vertex $i\in V$ write $\operatorname{del}_L(i)=\{\tau\in L : i\notin\tau\}$ (`deletion L i`) and $\operatorname{lk}_L(i)=\{\tau\in L : i\notin\tau,\ \tau\cup\{i\}\in L\}$ (`link L {i}`).
--
--   Then for every vertex $i\in V$ and every $t\in\mathbb R$ the following inclusions of face sets hold:
--   1. $K^t_f\subseteq K^{t+\delta}_g\subseteq K^{t+2\delta}_f$;
--   2. $\operatorname{del}_{K^t_f}(i)\subseteq\operatorname{del}_{K^{t+\delta}_g}(i)\subseteq\operatorname{del}_{K^{t+2\delta}_f}(i)$;
--   3. $\operatorname{lk}_{K^t_f}(i)\subseteq\operatorname{lk}_{K^{t+\delta}_g}(i)\subseteq\operatorname{lk}_{K^{t+2\delta}_f}(i)$.
-- source:
--   https://arxiv.org/abs/2609.02858v1, §3.5 (Stability), Lemma 3.14 (Kaiyue He, Faisal Suwayyid, Guo-Wei Wei, Localized Persistent Commutative Algebra)

import Definitions.hex_71.hex_71.Def_LPCA_Solutions_LPCA_InterleavedFiltrations_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open LPCA

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]

theorem LPCA.interleavedFiltrations (K : Complex V)
    (f g : Finset V → ℝ) (hf : FiltrationMonotone K f) (hg : FiltrationMonotone K g)
    (i : V) (t : ℝ) :
    ((level K f hf t).faces ⊆ (level K g hg (t + filtrationDiscrepancy K f g)).faces ∧
      (level K g hg (t + filtrationDiscrepancy K f g)).faces ⊆
        (level K f hf (t + 2 * filtrationDiscrepancy K f g)).faces) ∧
    ((deletion (level K f hf t) i).faces ⊆
        (deletion (level K g hg (t + filtrationDiscrepancy K f g)) i).faces ∧
      (deletion (level K g hg (t + filtrationDiscrepancy K f g)) i).faces ⊆
        (deletion (level K f hf (t + 2 * filtrationDiscrepancy K f g)) i).faces) ∧
    ((link (level K f hf t) {i}).faces ⊆
        (link (level K g hg (t + filtrationDiscrepancy K f g)) {i}).faces ∧
      (link (level K g hg (t + filtrationDiscrepancy K f g)) {i}).faces ⊆
        (link (level K f hf (t + 2 * filtrationDiscrepancy K f g)) {i}).faces) := by sorry
