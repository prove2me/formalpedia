-- Prove2me | Theorems.hex_45.hex_b7.Thm_OAI_ExactDerandomization_exact_logarithmic_space_derandomization
-- name    : OAI.ExactDerandomization.exact_logarithmic_space_derandomization
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T16:09:15.755291+00:00
-- url     : https://prove2.me/theorems/45b7b513-3e7d-5a76-9254-8975d1bac31a
-- title:
--   Theorem 1.1 — L = RL = BPL
-- statement:
--   OpenAI, p. 2: “**Theorem 1.1** (Exact logarithmic-space derandomization). $\mathsf{L} = \mathsf{RL} = \mathsf{BPL}$.”
--
--   The statement: the classes `L`, `RL` and `BPL` of the bundle `Def_ExactDerandomization` are equal, written as `L = RL ∧ RL = BPL`. These are sets of languages of finite bit strings: `L` is decided by deterministic machines whose work space is at most $c \lceil \log_2(n+2) \rceil$ on inputs of length $n$; `RL` and `BPL` are decided by randomized machines in such space that halt within $c\,(n+2)^k$ steps on every coin sequence, with acceptance probability $0$ on non-members and at least $1/2$ on members (`RL`), or at most $1/3$ and at least $2/3$ (`BPL`). The bundle's statement gives the machine model in full.
--
--   The paper's quantitative form, Theorem 1.2 (a deterministic algorithm approximating the acceptance probability to within $2^{-q}$ in $O(\log(n+2) + q)$ space), and its compiler, Theorem 13.1, are not part of this statement.
-- source:
--   OpenAI, Exact Derandomization of Logarithmic Space: L = RL = BPL, OpenAI Math Release preprint, September 23, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Exact-Derandomization-of-Logarithmic-Space-L-equals-RL-equals-BPL-September-23-2026/paper.pdf, p. 2, Theorem 1.1; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LogspaceEquality.lean (result family 103), Apache License 2.0

import Definitions.hex_43.hex_b7.Def_ExactDerandomization

namespace OAI.ExactDerandomization

theorem exact_logarithmic_space_derandomization :
    L = RL ∧ RL = BPL := by
  sorry

end OAI.ExactDerandomization
