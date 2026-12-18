-- Prove2me | Theorems.hex_28.hex_88.Thm_DecCosetMoE_lemma_6
-- name    : DecCosetMoE.lemma_6
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-08T10:47:52.309911+00:00
-- url     : https://prove2.me/theorems/2888e89e-f54b-55d7-bdca-4f62a4c26ab3
-- title:
--   Lemma 6 (Single-ciphertext SDE-CORR implies CPA security)
-- statement:
--   For every SDE scheme: (1) single-ciphertext SDE-CORR security (Definition 22 restricted to $N=1$) implies SDE-IND-CPA and SDE-IDEN-CPA security; (2) consequently SDE-CORR security implies both.
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - generalization: one fixed universal gate set (implicit) → every gate set G; reason: the statement holds for each gate set, in particular for the fixed one
--   - encoding: scheme algorithms are QPT/PPT algorithms (Definitions 13, 23, 32) → a scheme is given by the behaviour of its algorithms, and Efficient asks for QPT algorithms realizing Dec/Eval exactly and GenKey/Enc/Obf within negligible statistical distance; reason: exact uniform sampling from a set whose size is not a power of two (a random subspace) is impossible with a fixed number of coins; this is the standard meaning of efficient sampling
--   - encoding: the single-ciphertext game (adversaries outputting N = 1) → the SDE-CORR game in which a choice N ≠ 1 loses; reason: an adversary choosing N ≠ 1 does no better than one that chooses N = 1 with arbitrary messages in those branches
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Lemma 6, p. 36

import Mathlib
import Definitions.hex_b6.hex_5c.Def_DecCosetMoE_SDE

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Lemma 6 (Single-ciphertext SDE-CORR implies CPA security)** (arXiv:2608.18841v2, Lemma 6,
p. 36). Single-ciphertext SDE-CORR security (Definition 22 with `N = 1`) implies SDE-IND-CPA and
SDE-IDEN-CPA security. Consequently, both notions also follow from SDE-CORR security. -/
theorem lemma_6 (G : GateSet) (S : SDEScheme) (hS : S.IsSDE G) :
    (CorrSecure G S (fun N _ => N = 1) → IndCpaSecure G S ∧ IdenCpaSecure G S) ∧
      (SDECorrSecure G S → IndCpaSecure G S ∧ IdenCpaSecure G S) := by sorry

end DecCosetMoE
