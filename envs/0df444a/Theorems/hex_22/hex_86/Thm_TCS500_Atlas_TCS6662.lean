-- Prove2me | Theorems.hex_22.hex_86.Thm_TCS500_Atlas_TCS6662
-- name    : TCS500.Atlas.TCS6662
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:43.293306+00:00
-- url     : https://prove2.me/theorems/2286e8be-25ee-55fe-8261-862881400c49
-- title:
--   Optimal deterministic restricted-isometry matrices (TCS-6662)
-- statement:
--   Do there exist universal constants $C,B\ge1$, an integer $b\ge1$, and one deterministic algorithm $\mathcal A$ with the following property? For every integer pair $N\ge2$, $2\le s\le N$, given the pair in binary, $\mathcal A$ outputs an explicitly listed rational matrix $A\in\mathbb Q^{m\times N}$, with an integer row count $m\ge1$, in at most $BN^b$ Turing-machine steps, such that
--
--
--   $$
--   m\le C s\ln(eN/s)
--   $$
--
--
--   and
--
--
--   $$
--   \forall x\in\mathbb R^N\text{ with }|\operatorname{supp}(x)|\le s,\qquad \frac23\|x\|_2^2\le\|Ax\|_2^2\le\frac43\|x\|_2^2?
--   $$
--
--
--   The complete binary output must also have length at most $BN^b$. The constants and the algorithm are common to every pair $(N,s)$.
--
--   For $x=(x_1,\ldots,x_N)$, set $\operatorname{supp}(x)=\{j\in\{1,\ldots,N\}:x_j\ne0\}$ and $\|x\|_2^2=\sum_{j=1}^N x_j^2$. A vector is $s$-sparse if its support has size at most $s$, including the zero vector and all smaller supports. Matrix multiplication has its usual exact real meaning, $(Ax)_i=\sum_{j=1}^N A_{ij}x_j$, with rational entries viewed as reals. The displayed inequalities are the restricted isometry property of order $s$ with distortion $\delta=1/3$, for squared Euclidean norms. They must hold simultaneously for every support and every real choice of coefficients; no input distribution, typical-signal exception or probability of correctness is permitted. Columns need not be individually normalized to exactly one, provided the inequalities hold. The matrix is real, not complex.
--
--   Here $\ln$ is the natural logarithm and $e=\exp(1)$, so $\ln(eN/s)=1+\ln(N/s)$, which equals $1$ when $s=N$. The real-valued row upper bound is an inequality on the integer chosen by the algorithm; no additional rounding convention is needed. Constants $C,B,b$ cannot depend on dimension, sparsity, a signal or a support. The case $s=1$, excluded from the main domain, has the trivial single-row all-ones construction; at $s=N$, the identity matrix satisfies the geometric requirement. No compression promise such as $m<N$ is imposed in the dense regime.
--
--   Use one fixed deterministic multitape Turing machine with a finite alphabet, no advice, randomness or oracle, and ordinary bit-level computation. Time is polynomial in the ambient dimension $N$, not necessarily in the length of its binary input. In particular, the full matrix must be written; a succinct circuit for entries, an existential matrix description, or a real-number computation with unit-cost exact arithmetic is not the stated output model. All computation and output steps count toward the bound.
--
--   For a concrete self-delimiting binary encoding, let $u(t)=1^k0\operatorname{bin}(t+1)$ for $t\ge0$, where $k$ is the length of the binary expansion of $t+1$ without leading zeroes. The input is $u(N)u(s)$ with no extra bits. The output is $u(m)$ followed in row-major order by the $mN$ rational entries. Encode $p/q$ by one sign bit, $u(|p|)$ and $u(q)$, where $p\in\mathbb Z$, $q\ge1$, $\gcd(|p|,q)=1$, and zero has numerator zero, denominator one and sign bit zero. The sign bit is zero for nonnegative numerators and one for negative numerators. No trailing bits are allowed. This represents every output entry exactly and counts its denominator and numerator lengths. Requiring reduced fractions is an encoding convention, since integer gcd computation is polynomial time. Invalid binary inputs can be rejected without changing the valid-input target; no asymptotic bound is required on malformed encodings.
--
--   Give a complete mathematically correct proof checked in Lean that such a uniform deterministic construction exists, or an unconditional proof that it does not in the stated model. A positive answer supplies the finite algorithm and fixed constants and proves termination within the bit-time and output-length bounds, the row inequality and exact RIP for all permitted inputs and all real sparse vectors. The Lean proof must justify any rounding of other representations to the rational output actually printed. A negative answer must rule out every polynomial-time algorithm and choice of universal constants, not just one matrix family or verification method. A conditional lower bound alone is not an unconditional negative answer. Random existence, shorter random seeds, successful numerical recovery, statistical restricted isometry, a different norm, or an asymptotically larger row count does not suffice. This asks whether an algorithm meets the specified exact distortion guarantee; the numerical-target tolerance of 1/100 does not enlarge that guarantee.
-- source:
--   TCS-6662, Optimal deterministic restricted-isometry matrices, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6662. Matthew Fickus; Evan C. Lake Doubly transitive equiangular tight frames that contain regular simplices, Linear Algebra and its Applications 726 (2025), 113–163, DOI 10.1016/j.laa.2025.07.023; checked full arXiv:2302.08879v2, 21 July 2025, introduction and §2.1; publisher full text not retrieved in this pass https://www.sciencedirect.com/science/article/pii/S0024379525003143. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Finite.lean (AtlasA.TCS6662).

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations

theorem TCS500.Atlas.TCS6662 :
    AtlasA.TCS6662 := by sorry
