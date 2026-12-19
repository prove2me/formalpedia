-- Prove2me | Theorems.hex_0f.hex_44.Thm_ChoresWMMS_enc_prefix_free
-- name    : ChoresWMMS.enc_prefix_free
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:25:50.184535+00:00
-- url     : https://prove2.me/theorems/0f4455ad-69d0-5845-8426-e2b507ea5c20
-- title:
--   The codes `encNat` and `encRat` are prefix-free (unique decoding)
-- statement:
--   The binary codes used in the complexity statements of Theorem 2 are self-delimiting (prefix-free).
--
--   1. For natural numbers $a,b$ and bit strings $s,t$: if $\langle a\rangle s=\langle b\rangle t$ then $a=b$ and $s=t$. Here $\langle a\rangle$ is `encNat`: each binary digit of $a$ (least significant first) is preceded by a $1$, and the code ends with a $0$.
--   2. For rationals $p,q$ and bit strings $s,t$: if $\langle p\rangle s=\langle q\rangle t$ then $p=q$ and $s=t$. Here $\langle p\rangle$ is `encRat`: a sign bit followed by the codes of $|\mathrm{num}(p)|$ and $\mathrm{den}(p)$.
--
--   Every machine in the decomposition of Theorem 2 reads concatenations such as $\langle I\rangle\langle\alpha\rangle\langle\mu_1\rangle\cdots\langle\mu_n\rangle$. Prefix-freeness is what makes such inputs uniquely decodable from left to right, and what makes the functions in those statements well defined on their inputs.
-- source:
--   arXiv:2510.06581v2, Theorem 2 (p. 8) and Appendix A.2 (pp. 29-30): inputs of the polynomial-time algorithm; encoding fixed in the platform definition ChoresWMMS_Complexity.

import Definitions.hex_21.hex_44.Def_ChoresWMMS_Complexity

namespace ChoresWMMS

open RatInstance

theorem enc_prefix_free :
    (∀ (a b : ℕ) (s t : List Bool), encNat a ++ s = encNat b ++ t → a = b ∧ s = t) ∧
    (∀ (p q : ℚ) (s t : List Bool), encRat p ++ s = encRat q ++ t → p = q ∧ s = t) := by sorry

end ChoresWMMS
