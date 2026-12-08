-- Prove2me | Theorems.hex_28.hex_32.Thm_CityICM_no_feedforward_attack
-- name    : CityICM.no_feedforward_attack
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:11.074599+00:00
-- url     : https://prove2.me/theorems/2832d6f3-bf33-5e00-95b9-caad123ec589
-- title:
--   Compression functions without feed-forward have constant-query collision and preimage attacks
-- statement:
--   Let $\psi:K\to B$ be arbitrary and $g^E(k,x)=E_k(x)+\psi(k)$. (1) For any two distinct keys $k\ne k'$ there is an adversary making at most two queries that, for every cipher $E$, outputs $p\ne p'$ with $g^E(p)=g^E(p')$. (2) For every key $k$ and target $\sigma$ there is an adversary making at most one query that, for every cipher $E$, outputs $(k,x)$ with $g^E(k,x)=\sigma$.
-- source:
--   B. Preneel, R. Govaerts, J. Vandewalle, Hash Functions Based on Block Ciphers: A Synthetic Approach, CRYPTO 1993; J. Black, P. Rogaway, T. Shrimpton, Black-Box Analysis of the Block-Cipher-Based Hash-Function Constructions from PGV, CRYPTO 2002, https://eprint.iacr.org/2002/066 (the insecure schemes; cited by content)

import Mathlib
import Definitions.hex_45.hex_0b.Def_CityICM

namespace CityICM

/-- **Compression functions without feed-forward are insecure.** Let
`f^E(k, x) = E_k(x) + ψ(k)` for an arbitrary `ψ` (for instance `E_k(x)` itself, or
`E_k(x) + k` when `K = B`). For any two distinct keys there is an adversary making two
queries that outputs a collision of `f^E` for every cipher `E`; and for every key `k` and
every target `σ` there is an adversary making one query that outputs a preimage of `σ`
with key `k` for every cipher `E`. -/
theorem no_feedforward_attack {K B : Type} [AddCommGroup B] (ψ : K → B) :
    (∀ k k' : K, k ≠ k' →
      ∃ A : OComp (Query K B) B ((K × B) × (K × B)), A.Bounded 2 ∧
        ∀ E : Cipher K B, (A.eval (icO E)).1 ≠ (A.eval (icO E)).2 ∧
          noFF ψ E (A.eval (icO E)).1 = noFF ψ E (A.eval (icO E)).2) ∧
    (∀ (k : K) (σ : B),
      ∃ A : OComp (Query K B) B (K × B), A.Bounded 1 ∧
        ∀ E : Cipher K B, (A.eval (icO E)).1 = k ∧ noFF ψ E (A.eval (icO E)) = σ) := by
  sorry

end CityICM
