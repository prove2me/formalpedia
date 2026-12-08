-- Prove2me | Theorems.hex_2e.hex_5e.Thm_DecCosetMoE_theorem_18
-- name    : DecCosetMoE.theorem_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:51:40.766485+00:00
-- url     : https://prove2.me/theorems/2e5e1309-8abd-5647-b860-c74904594aab
-- title:
--   Theorem 18 (IND-CPA does not imply IDEN-CPA or strong CPA)
-- statement:
--   Assuming post-quantum iO and post-quantum one-way functions, there exists a perfectly correct IND-CPA-secure SDE scheme (superlogarithmic message length) that is neither IDEN-SEARCH secure nor strong-CPA secure; the same scheme is also not IDEN-CPA, not IND-SEARCH and not CPA+ secure (every separation of Figure 1 with left-hand notion SDE-IND-CPA, §4.3.1 item 5).
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - reading: a fixed universal gate set (implicit) → every gate set G that is universal and contains H and T exactly (IsStdGateSet); reason: the constructions apply Hadamard transforms and reversible classical computation exactly; Clifford+T is such a gate set
--   - encoding: scheme algorithms are QPT/PPT algorithms (Definitions 13, 23, 32) → a scheme is given by the behaviour of its algorithms, and Efficient asks for QPT algorithms realizing Dec/Eval exactly and GenKey/Enc/Obf within negligible statistical distance; reason: exact uniform sampling from a set whose size is not a power of two (a random subspace) is impossible with a fixed number of coins; this is the standard meaning of efficient sampling
--   - reading: post-quantum one-way functions (not defined in the paper) → IsPQOWF: deterministic polynomial-time f with negligible inversion probability for QPT inverters on uniform inputs; reason: standard definition (§3.1: "one-way functions means post-quantum secure one-way functions")
--   - reading: "every displayed separation in Figure 1 whose left-hand notion is SDE-IND-CPA" → not IDEN-CPA, not IND-SEARCH, not CPA+ (with not IDEN-SEARCH, not strong CPA); reason: §4.3.1 item 5 (p. 51) lists them; Figure 1 (p. 35) draws IND-CPA ⇏ strong CPA, IDEN-CPA, IND-SEARCH, IDEN-SEARCH
--   - reading: message length (M = {0,1}^λ in the proof) → superlogarithmic, polynomially bounded message length in the conclusion; reason: §4.3 standing assumption
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Theorem 18, p. 47

import Mathlib
import Definitions.hex_b6.hex_5c.Def_DecCosetMoE_SDE

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Theorem 18 (Independent CPA does not imply identical CPA or strong CPA)**
(arXiv:2608.18841v2, Theorem 18, p. 47). Assuming post-quantum-secure iO and post-quantum-secure
one-way functions, there exists a perfectly correct IND-CPA-secure SDE scheme (with
superlogarithmic message length) that is neither IDEN-SEARCH secure nor strong-CPA secure. The
same scheme establishes every displayed separation in Figure 1 whose left-hand notion is
SDE-IND-CPA: it is also not IDEN-CPA, not IND-SEARCH and not CPA⁺ secure (§4.3.1, item 5). -/
theorem theorem_18 (G : GateSet) (hG : IsStdGateSet G) (hiO : IOExists G) (hOWF : OWFExists G) :
    ∃ S : SDEScheme, S.IsSDE G ∧ S.PerfectlyCorrect ∧ SuperLog S.msgLen ∧ PolyBounded S.msgLen ∧
      IndCpaSecure G S ∧ ¬ IdenSearchSecure G S ∧ ¬ StrongCpaSecure G S ∧ ¬ IdenCpaSecure G S ∧
      ¬ IndSearchSecure G S ∧ ¬ CpaPlusSecure G S := by sorry

end DecCosetMoE
