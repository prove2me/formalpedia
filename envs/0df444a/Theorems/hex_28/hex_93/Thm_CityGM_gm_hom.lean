-- Prove2me | Theorems.hex_28.hex_93.Thm_CityGM_gm_hom
-- name    : CityGM.gm_hom
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:03:51.551236+00:00
-- url     : https://prove2.me/theorems/2893b368-69a7-5828-8ebd-171cbb23453f
-- title:
--   XOR-homomorphism of Goldwasser–Micali
-- statement:
--   Let $N = pq$ with $p \neq q$ odd primes, $x$ a unit, $b_1, b_2$ bits and $r_1, r_2$ units. Then $\mathsf{Enc}(b_1; r_1)\cdot \mathsf{Enc}(b_2; r_2) = \mathsf{Enc}(b_1 \oplus b_2;\, r_1 r_2 x^{b_1 b_2})$ where $\mathsf{Enc}(b; r) = x^b r^2$. Moreover the decryption map $c \mapsto [c^{(p-1)/2} \not\equiv 1 \pmod p]$ is a homomorphism from $((\mathbb Z/N)^\times, \cdot)$ to $(\{0,1\}, \oplus)$.
-- source:
--   Goldwasser–Micali, "Probabilistic encryption", JCSS 28(2), 1984, https://doi.org/10.1016/0022-0000(84)90070-9; Katz–Lindell, Introduction to Modern Cryptography (3rd ed.), §15.4 (Goldwasser–Micali), §15.5 (Rabin), §9.2 (Chinese remaindering)

import Mathlib
import Definitions.hex_db.hex_cd.Def_CityGM

namespace CityGM
theorem gm_hom (k : Key) (x : (ZMod k.N)ˣ) (b₁ b₂ : Bool) (r₁ r₂ : (ZMod k.N)ˣ) :
    gmEncBit x b₁ r₁ * gmEncBit x b₂ r₂ =
        gmEncBit x (xor b₁ b₂) (r₁ * r₂ * x ^ (if b₁ && b₂ then 1 else 0)) ∧
      ∀ c₁ c₂ : (ZMod k.N)ˣ, gmDec k ((c₁ * c₂ : (ZMod k.N)ˣ) : ZMod k.N) =
        xor (gmDec k (c₁ : ZMod k.N)) (gmDec k (c₂ : ZMod k.N)) := by sorry
end CityGM
