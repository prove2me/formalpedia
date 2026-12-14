-- Prove2me | Theorems.hex_34.hex_92.Thm_TCS7167BinaryISIS_inversion_transfer
-- name    : TCS7167BinaryISIS.inversion_transfer
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:03:27.603731+00:00
-- url     : https://prove2.me/theorems/3492eaad-ba7d-5a4d-9d56-065b677cdf66
-- title:
--   Inverting Ajtai's function reduces to binary ISIS with negligible loss
-- statement:
--   **Inversion reduces to binary ISIS with a negligible statistical loss.** For every sampler $I$ and every $N$, with $j$ the level of $N$:
--   $$\Pr[\,I \text{ inverts the candidate on a uniform } N\text{-bit input}\,] \le \mathrm{solve}(I,N) + 2^{-2j\,2^j},$$
--   and $N \mapsto 2^{-2j\,2^j}$ is negligible.
--
--   The same sampler $I$ is used on both sides, with the identical challenge format. Two facts are needed. First, any preimage of `output N A (A x)`, at any length, carries the same matrix and so yields a binary $x'$ with $Ax' = Ax$. Second, the leftover hash lemma (collision-probability form): for distinct binary $x \neq x'$, $\Pr_A[Ax = Ax'] = q^{-n}$, because $A(x-x') = 0$ fixes one column modulo the unit $\pm1$. Hence, for every test with values in $[0,1]$, hashing a uniform $x$ is at most $\sqrt{q^n/2^m} = 2^{-2j\,2^j}$ better than a uniform target $t$.
-- source:
--   M. Ajtai, Generating hard instances of lattice problems, STOC 1996, pp. 99-108 (ECCC TR96-007), the function A x mod q on 0/1 vectors; C. Gentry, C. Peikert, V. Vaikuntanathan, Trapdoors for hard lattices and new cryptographic constructions, STOC 2008, https://eprint.iacr.org/2007/432 (inhomogeneous SIS). Instantiated with n = 2^j, q = 2^(4j), m = 8j 2^j. Target: TCS-7167, https://vaclavrozhon.github.io/atlas/index.html#TCS-7167

import Definitions.hex_84.hex_c3.Def_TCS7167_BinaryISIS
open Atlas500.B TCS7167BinaryISIS

theorem TCS7167BinaryISIS.inversion_transfer :
    negligible (fun N => 1 / (2:ℝ)^(2 * level N * 2^level N)) ∧
    ∀ (I : Sampler Word Word) (N : ℕ),
      dollars N (fun w =>
        let y := candidate (List.ofFn w)
        mean I id (tuple [unary N, y, []]) (fun z => indicator (candidate z = y))) ≤
      solve I N + 1 / (2:ℝ)^(2 * level N * 2^level N) := by sorry
