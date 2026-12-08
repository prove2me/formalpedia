-- Prove2me | Theorems.hex_02.hex_43.Thm_TCS500_Atlas_TCS1056
-- name    : TCS500.Atlas.TCS1056
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:25.588155+00:00
-- url     : https://prove2.me/theorems/0243b7c9-cfcc-5197-8d58-c10414226570
-- title:
--   Majority outside constant-depth modular circuits (TCS-1056)
-- statement:
--   Is $\mathrm{MAJ}\notin\mathrm{ACC}^{0}$? Precisely, for every fixed modulus $m\geq2$, depth bound $d\geq1$, constants $C\geq1$, $k\geq1$, and $N\geq1$, is there an input length $n\geq N$ for which no depth-at-most-$d$ circuit over AND, OR, NOT and $\mathrm{MOD}_{m}$, with at most $C(n+1)^k$ gates, computes $\mathrm{MAJ}_{n}$ exactly?
--
--   For $x\in\{0,1\}^{n}$, $\mathrm{MAJ}_{n}(x)=1$ if and only if $\sum_{i=1}^{n}x_i\geq\lceil n/2\rceil$. An ACC circuit is a finite acyclic Boolean circuit with one output, unbounded-fan-in AND, OR and $\mathrm{MOD}_m$ gates, fan-in-one NOT gates, and constants. A $\mathrm{MOD}_{m}$ gate outputs one precisely when the sum of its Boolean inputs is divisible by $m$. Depth is the maximum number of noninput gates on an input-output path, including NOT gates. Size is the number of noninput gates; counting wires instead gives the same polynomial-size class. The modulus, depth and polynomial-size constants are fixed for the whole family and cannot depend on $n$. Circuits may be chosen separately for every length, without any construction algorithm, uniformity or bound on fan-out. The class $\mathrm{ACC}^{0}$ is the union of these polynomial-size, constant-depth families over all fixed moduli. Allowing a fixed finite collection of moduli is equivalent, by using their common multiple with a constant-size gate substitution. All assignments must be computed correctly; no probability of error is allowed.
--
--   Give a complete Lean-checked proof of the universal lower-bound statement, or refute it by proving the existence of fixed $m,d,C,k$ and circuits of size at most $C(n+1)^k$ computing majority for every input length. Refuting one fixed size exponent is insufficient for a positive answer. Results for a prime modulus, a restricted wiring symmetry, uniform circuits alone or a different hard function do not meet the complete criterion.
-- source:
--   TCS-1056, Majority outside constant-depth modular circuits, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-1056. Stasys Jukna Boolean Function Complexity: Advances and Frontiers (author's early draft), Section 12.6, especially Research Problem 12.28; printed p. 352 in the locally saved early draft. https://web.vu.lt/mif/s.jukna/boolean/index.html. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Circuits.lean (AtlasA.TCS1056).

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations

theorem TCS500.Atlas.TCS1056 :
    AtlasA.TCS1056 := by sorry
