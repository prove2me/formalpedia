-- Prove2me | Theorems.hex_2d.hex_44.Thm_IOM_alphaMax_eq
-- name    : IOM.alphaMax_eq
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T12:02:25.57048+00:00
-- url     : https://prove2.me/theorems/2d445c37-b947-4713-9d37-d13b56dd9a6c
-- title:
--   §6.3 — α_max = 3524578, attained at four values of r
-- statement:
--   Let $\alpha_r$ be the number of distinct strings $\mathsf{str}_{32}(\mathsf{int}(Y) + r \bmod 2^{32}) \oplus Y$ with $Y \in \{0,1\}^{32}$, and $\alpha_{\max} = \max\{\alpha_r \mid 0 \le r \le 2^{32} - 1\}$. Then $\alpha_{\max} = 3524578$, and for $0 \le r \le 2^{32} - 1$, $\alpha_r = \alpha_{\max}$ holds exactly when $r$ is one of $\mathtt{0x2aaaaaab}$, $\mathtt{0xaaaaaaab}$, $\mathtt{0x55555555}$, $\mathtt{0xd5555555}$.
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), p. 10, §6.3, α_max = 3524578

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem alphaMax_eq :
    alphaMax = 3524578 ∧
      ∀ r ≤ 2 ^ 32 - 1, alpha r = alphaMax ↔
        r ∈ ({0x2aaaaaab, 0xaaaaaaab, 0x55555555, 0xd5555555} : Finset ℕ) := by sorry

end IOM
