-- Prove2me | Theorems.hex_18.hex_68.Thm_TCS500_Atlas_TCS6977
-- name    : TCS500.Atlas.TCS6977
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:54.773483+00:00
-- url     : https://prove2.me/theorems/186855a0-3f91-5f71-a16b-a7018902f25f
-- title:
--   Ruling out quasilinear-time SAT without a space restriction (TCS-6977)
-- statement:
--   Is Boolean-formula satisfiability outside deterministic quasilinear time, with no independent bound on the algorithm’s working memory? In the uniform random-access model below, the exact target is
--
--
--   $$
--   \mathrm{SAT}\notin\bigcup_{k\in\mathbb N}\mathrm{DTIME}\!\left[N\left\lceil\log_2(N+2)\right\rceil^k\right],
--   $$
--
--
--   where $N$ is the full bit length of the explicitly written formula and $\mathbb N$ includes zero. Thus every fixed polynomial-logarithmic factor must be excluded. The formulation uses this meaning of the source’s “near-linear time”; the stronger exclusion of all $N^{1+o(1)}$-time algorithms is not required.
--
--   Use [SAT](https://vaclavrozhon.github.io/atlas/definitions.html#sat) on fully written formula trees with Boolean constants. Each variable occurrence carries a binary identifier in $\{1,\ldots,N\}$, and identifiers may be unused. The formula uses a self-delimiting prefix encoding with gate tokens and delimited identifiers. Every token and occurrence counts toward $N$. Reject malformed strings.
--
--   Fix a uniform deterministic word-RAM with logarithmic-size words. A machine is one finite program independent of $N$, together with a fixed integer $b\ge1$ giving word length $w_N=b\lceil\log_2(N+2)\rceil$. It has a fixed number of word registers and an initially zero writable memory array addressed by $w_N$-bit integers. The input is separately read-only, packed into words with zero padding in its final word, and its bit length is available. One step is a register copy, Boolean bitwise operation, addition or subtraction modulo $2^{w_N}$, comparison, conditional branch, shift by a register-specified count, or indexed read/write of one word. Shifts by at least $w_N$ return zero. Registers and memory words contain exactly $w_N$ bits; no unbounded-integer operation has unit cost. The program has no advice, oracle, nondeterminism or random bits. It halts with a single accept/reject answer on every input. Standard additional arithmetic operations on logarithmic words can be implemented with polynomial-logarithmic overhead and do not change the union of time bounds in this question.
--
--   There is no logarithmic, sublinear or other independent workspace requirement. The algorithm may use any addressable working memory it can access during its allowed running time. Initial memory is zero, not an input-dependent precomputed table; reading and writing memory are charged. The word-size/address convention is the ordinary polynomial-address-space convention of this RAM model, not a small-space promise. In particular, maintaining an input-sized array is allowed. The purpose of random access is to charge actual computation rather than the distance a sequential input head must travel.
--
--   For a fixed $k$, membership in the displayed time class means that some one machine and constant $D\in\mathbb N_{\ge1}$ correctly decide every input $x$ within
--
--
--   $$
--   D(N+2)\left\lceil\log_2(N+2)\right\rceil^k
--   $$
--
--
--   steps, including parsing and rejection of malformed inputs. Here $k,D,b$ and the finite program are independent of the particular input and its length. The target’s positive statement excludes every such choice. Its negative statement requires just one correct algorithm and one fixed exponent $k$; it does not require a linear-time algorithm.
--
--   The chosen bound is $N\,\mathrm{polylog}(N)$, the union over all fixed logarithmic powers. It is smaller than the broader $N^{1+o(1)}$ family: for example, $N2^{\sqrt{\log_2 N}}$ is in the latter family but exceeds $N(\log N)^k$ for every fixed $k$. Excluding every $N\,\mathrm{polylog}(N)$ algorithm does not require proving a fixed exponent lower bound $N^{1+\varepsilon}$. The clarification retains the absence of a memory restriction and records which of these meanings is being benchmarked.
--
--   Give a complete Lean-checked proof or refutation of the displayed time-only nonmembership statement for the stated uniform machine and input model. A positive answer must exclude all fixed $k,D,b$ and all correct total programs, with no extra workspace restriction. Equivalently, for every correct total program, every $k$, and every $D$, some input exceeds its proposed quasilinear bound. A negative answer must provide one program and fixed constants and prove correctness and that time bound on all inputs. A lower bound only for logarithmic-memory algorithms, a restricted SAT-solver family, a particular input distribution, or a sequential-access model does not establish this RAM target. A conditional lower bound under P ≠ NP or an exponential-time hypothesis is not an unconditional solution. Exact asymptotic quantifiers apply; no finite timing experiment or numerical error tolerance settles the question.
-- source:
--   TCS-6977, Ruling out quasilinear-time SAT without a space restriction, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6977. Lance Fortnow The Status of the P versus NP Problem, Communications of the ACM 52(9), 78–86; author manuscript §10, Conclusion, PDF p.6, asks to rule out near-linear-time Boolean-formula satisfiability without adding a space bound. https://lance.fortnow.com/papers/files/pnp-cacm.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/RAM.lean (AtlasA.RAM.TCS6977).

import Definitions.hex_2f.hex_55.Def_TCS500_A_Network

theorem TCS500.Atlas.TCS6977 :
    AtlasA.RAM.TCS6977 := by sorry
