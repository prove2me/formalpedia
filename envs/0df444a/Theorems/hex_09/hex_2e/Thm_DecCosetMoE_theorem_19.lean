-- Prove2me | Theorems.hex_09.hex_2e.Thm_DecCosetMoE_theorem_19
-- name    : DecCosetMoE.theorem_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:07:10.562505+00:00
-- url     : https://prove2.me/theorems/092e74e4-c1d8-5dce-9400-31acb2b6358a
-- title:
--   Theorem 19 (Adding iO security)
-- statement:
--   Let $\mathrm{Circ}_{\ell_{in},\ell_{out}}$ be the class of polynomial-size circuits $\{0,1\}^{\ell_{in}}\to\{0,1\}^{\ell_{out}}$ keyed by their descriptions. If post-quantum iO exists and there is a UPO scheme for this class with $\lambda^c$-entropic correlated UPO security, then there is a UPO scheme for this class with both $\lambda^c$-entropic correlated UPO security and iO-security; consequently the same holds for every polynomial-size keyed subclass.
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - reading: a fixed universal gate set (implicit) → every gate set G that is universal and contains H and T exactly (IsStdGateSet); reason: the constructions apply Hadamard transforms and reversible classical computation exactly; Clifford+T is such a gate set
--   - encoding: scheme algorithms are QPT/PPT algorithms (Definitions 13, 23, 32) → a scheme is given by the behaviour of its algorithms, and Efficient asks for QPT algorithms realizing Dec/Eval exactly and GenKey/Enc/Obf within negligible statistical distance; reason: exact uniform sampling from a set whose size is not a power of two (a random subspace) is impossible with a fixed number of coins; this is the standard meaning of efficient sampling
--   - encoding: classical circuits and their descriptions → the published Boolean circuits PPADSIS.SubexpSIS.Circuit with their injective encoding; subspaces given to algorithms by their reduced row echelon basis; reason: no instance changes
--   - reading: GenPuncture / Correlated-Puncture with all circuits "padded to the same size" (pp. 58–59) → a puncturing kit: deterministic polynomial-time constructions with the functionality of eqs. (64), (67), outputs of one common size for replacement circuits of bounded size, correlated puncturing with b_B = b_C = 0 (resp. 1) equal to the padded base circuit (resp. GenPuncture); reason: the paper treats these circuits as canonical; Lemma 9's proof uses the two identities
--   - reading: "polynomial-size circuits … padded" (keys are circuit descriptions) → circuit descriptions of the given shape, of size at most the kit's common size when used in an experiment; reason: the common padded size bounds the circuits compared
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Theorem 19, p. 60

import Mathlib
import Definitions.hex_31.hex_b4.Def_DecCosetMoE_CP

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Theorem 19 (Adding iO security)** (arXiv:2608.18841v2, Theorem 19, p. 60). Let
`Circ_{ℓin,ℓout}` be the class of polynomial-size circuits `{0,1}^{ℓin} → {0,1}^{ℓout}`, keyed by
their descriptions. If there exist post-quantum secure iO and a UPO scheme for `Circ_{ℓin,ℓout}`
satisfying `κ`-entropic correlated UPO security (`κ = λ^c`), then there is a UPO scheme for this
class satisfying both `κ`-entropic correlated UPO security and iO-security. Consequently, the same
holds for every polynomial-size keyed subclass `C ⊆ Circ_{ℓin,ℓout}`. -/
theorem theorem_19 (G : GateSet) (hG : IsStdGateSet G) (lin lout : ℕ → ℕ) (hlin : PolyBounded lin)
    (hlout : PolyBounded lout) (c : ℝ) (hc : 0 < c) (P : PunctKit) (hP : P.Valid lin)
    (hPs : PolyBounded P.size) (hiO : IOExists G)
    (hU : ∃ U : UPOScheme, U.IsUPO G (allCircs lin lout) ∧
      CorrUPOSecure G U (circClass lin lout) P fun lam => (lam : ℝ) ^ c) :
    ∃ U' : UPOScheme, U'.IsUPO G (allCircs lin lout) ∧
      CorrUPOSecure G U' (circClass lin lout) P (fun lam => (lam : ℝ) ^ c) ∧
      IOSecureUPO G U' (allCircs lin lout) ∧
      ∀ K : KeyedClass, K.lin = lin → K.lout = lout → K.PolySize →
        CorrUPOSecure G U' K P (fun lam => (lam : ℝ) ^ c) ∧ IOSecureUPO G U' K.mem := by sorry

end DecCosetMoE
