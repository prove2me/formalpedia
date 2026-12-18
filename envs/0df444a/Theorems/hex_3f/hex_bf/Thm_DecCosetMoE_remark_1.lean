-- Prove2me | Theorems.hex_3f.hex_bf.Thm_DecCosetMoE_remark_1
-- name    : DecCosetMoE.remark_1
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-08T10:51:36.519776+00:00
-- url     : https://prove2.me/theorems/3fbfa891-9b48-54ec-ab48-46391b821f9c
-- title:
--   Remark 1 (A stronger form of strong CPA)
-- statement:
--   For every SDE-CORR-secure SDE scheme, every QPT adversary whose two decryptors always output bits and every inverse polynomial $\gamma$, the test with acceptance projector $T_\gamma=1[|H_B|\ge\gamma]\otimes1[|H_C|\ge\gamma]$, $H_X=P_X-I/2$ with $P_X$ the CPA acceptance operator of $X$'s decryptor, accepts with negligible probability.
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - generalization: one fixed universal gate set (implicit) → every gate set G; reason: the statement holds for each gate set, in particular for the fixed one
--   - encoding: scheme algorithms are QPT/PPT algorithms (Definitions 13, 23, 32) → a scheme is given by the behaviour of its algorithms, and Efficient asks for QPT algorithms realizing Dec/Eval exactly and GenKey/Enc/Obf within negligible statistical distance; reason: exact uniform sampling from a set whose size is not a power of two (a random subspace) is impossible with a fixed number of coins; this is the standard meaning of efficient sampling
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Remark 1, p. 42

import Mathlib
import Definitions.hex_b6.hex_5c.Def_DecCosetMoE_SDE

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Remark 1 (A stronger form of strong CPA)** (arXiv:2608.18841v2, Remark 1, p. 42). For every
SDE-CORR-secure scheme, every QPT adversary whose two decryptors always output bits, and every
inverse polynomial `γ`, the test with acceptance projector
`T_γ = 1[|H_B| ≥ γ] ⊗ 1[|H_C| ≥ γ]`, `H_X = P_X − I/2` (`P_X` the CPA acceptance operator of `X`'s
decryptor), accepts with negligible probability. -/
theorem remark_1 (G : GateSet) (S : SDEScheme) (hS : S.IsSDE G) (hcorr : SDECorrSecure G S)
    (A B C : QAlg G) (hB : AlwaysBit B) (hC : AlwaysBit C) (γ : ℕ → ℝ) (hγ : IsInvPoly γ) :
    NegBound (tgammaWin S A B C γ) fun _ => 0 := by sorry

end DecCosetMoE
