-- Prove2me | Theorems.hex_05.hex_3a.Thm_CryptologyCity_kr00_uniform
-- name    : CryptologyCity.kr00_uniform
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T20:57:12.156366+00:00
-- url     : https://prove2.me/theorems/053a4115-a41a-5b4c-afd9-83aac277cdf3
-- title:
--   KR00 chameleon hash is uniform
-- statement:
--   Let $p$ be prime and let $g$ generate a finite group $G$ of order $p$. For every trapdoor $x \in \mathbb Z_p \setminus \{0\}$ and every message $m$, the law of $g^m (g^x)^r$ for uniform $r \in \mathbb Z_p$ is the uniform law on $G$. In particular it does not depend on $m$.
-- source:
--   Cryptology City, DLOG ⇒ Chameleon hash (Krawczyk–Rabin), https://cryptology.city/Reductions/prime-order-dlog-to-chameleon-hash-function-kr00 (Sketch: uniformity). Uniformity: https://cryptology.city/Primitives/chameleon-hash-function#uniformity.

import Definitions.hex_a1.hex_be.Def_CryptologyCity_DLogCommitments
open scoped ENNReal

namespace CryptologyCity

theorem kr00_uniform {G : Type*} [Group G] [Fintype G] (g : G) (p : ℕ) [Fact p.Prime]
    (hg : IsCyclicGroupOfOrder g p) (x : ZMod p) (hx : x ≠ 0) (m : ZMod p) :
    (PMF.uniformOfFintype (ZMod p)).map (fun r => pedersen g (g ^ x.val) m r) =
      PMF.uniformOfFintype G := by sorry

end CryptologyCity
