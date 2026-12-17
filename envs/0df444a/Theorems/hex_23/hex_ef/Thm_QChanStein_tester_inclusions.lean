-- Prove2me | Theorems.hex_23.hex_ef.Thm_QChanStein_tester_inclusions
-- name    : QChanStein.tester_inclusions
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:53.309249+00:00
-- url     : https://prove2.me/theorems/23efa0f9-e2d8-5a91-ac0f-d04eb92725dd
-- title:
--   Tester-class inclusions $\mathrm{par}\subseteq\mathrm{ada}\subseteq\mathrm{gen}$ (Section 2, p. 4)
-- statement:
--   For every $n\ge1$, every parallel $n$-slot tester (2.4) is adaptive (2.5), and every adaptive $n$-slot tester obeys the general normalization (2.6): $\mathrm{par}\subseteq\mathrm{ada}\subseteq\mathrm{gen}$. (On the page, a parallel normalizer $\sigma_{A^n}$ satisfies (2.5) with $R^{(k)}=\operatorname{Tr}_{A_{k+1}\cdots A_n}\sigma_{A^n}\otimes1_{B_1\cdots B_{k-1}}$, printed $\Xi^{(k)}$.)
--
--   Differences from the source:
--   - reading: Ξ^(k) = Tr_{A_{k+1}⋯A_n} σ ⊗ 1_{B_1⋯B_{k−1}} as the adaptive normalizers → only the inclusions are stated; the normalizers are the R^(k) of (2.5); reason: the page writes Ξ^(k) for the R^(k) of (2.5); the witnesses are not part of the conclusion
--   - encoding: adaptive normalizers on A_1B_1⋯A_{k−1}B_{k−1}A_k in chronological order → R k on (Fin (k+1) → a) × (Fin k → b), recursion through ptraceLastA and kronLastB; reason: the grouped order is related to the chronological one by a fixed permutation (p. 4)
--   - encoding: operators on A^nB^n (A factors first) and J^C = (id_A ⊗ C)(|Γ⟩⟨Γ|) (2.1) → matrices indexed by (Fin n → a) × (Fin n → b); choiAB C is the published choi C (indexed b × a) with its factors swapped; reason: relabelling of the same basis; no instance changes
--   - encoding: n-slot testers with n a positive integer → hypothesis 1 ≤ n; reason: the paper's slot number n is a positive integer
-- source:
--   arXiv:2609.30268v1, Tester-class inclusions par ⊆ ada ⊆ gen (Section 2, p. 4), p. 4

import Mathlib
import Definitions.hex_0d.hex_a6.Def_QChanStein_Smoothing

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

namespace QChanStein

open RegChannelRenyi

/-- Tester-class inclusions `par ⊆ ada ⊆ gen` (arXiv:2609.30268v1, Section 2, p. 4): a parallel
normalizer satisfies the adaptive constraints (2.5) (with
`R^{(k)} = Tr_{A_{k+1}⋯A_n} σ ⊗ 1_{B_1⋯B_{k−1}}`) and every adaptive tester obeys the general
normalization (2.6). -/
theorem tester_inclusions {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n : ℕ) (hn : 1 ≤ n) :
    parTesters a b n ⊆ adaTesters a b n ∧ adaTesters a b n ⊆ genTesters a b n := by sorry

end QChanStein
