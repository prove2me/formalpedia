-- Prove2me | Theorems.hex_3b.hex_33.Thm_DecCosetMoE_theorem_28
-- name    : DecCosetMoE.theorem_28
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:07:34.751668+00:00
-- url     : https://prove2.me/theorems/3b33ef60-52f2-5a07-8ddd-dfb51cac129e
-- title:
--   Theorem 28 (Unpredictability-style copy protection from UPO)
-- statement:
--   Let $D_X$ be the joint distribution induced by $\mathrm{Samp}_{CP}$, $m=\ell_{out}\in\omega(\log\lambda)$, and let Circ be two-point unpredictability-style puncturable w.r.t. $(D_{Circ},\mathrm{Samp}_{CP})$. If $\Pi$ satisfies $D_X$-generalized UPO security (with the generalized puncturing that applies Puncture and then programs $\mu_B(x_B)$, $\mu_C(x_C)$), then $CP_\Pi$ satisfies unpredictability-style copy-protection security w.r.t. $(D_{Circ},\mathrm{Samp}_{CP})$.
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - generalization: one fixed universal gate set (implicit) → every gate set G; reason: the statement holds for each gate set, in particular for the fixed one
--   - encoding: scheme algorithms are QPT/PPT algorithms (Definitions 13, 23, 32) → a scheme is given by the behaviour of its algorithms, and Efficient asks for QPT algorithms realizing Dec/Eval exactly and GenKey/Enc/Obf within negligible statistical distance; reason: exact uniform sampling from a set whose size is not a power of two (a random subspace) is impossible with a fixed number of coins; this is the standard meaning of efficient sampling
--   - encoding: classical circuits and their descriptions → the published Boolean circuits PPADSIS.SubexpSIS.Circuit with their injective encoding; subspaces given to algorithms by their reduced row echelon basis; reason: no instance changes
--   - reading: GenPuncture / Correlated-Puncture with all circuits "padded to the same size" (pp. 58–59) → a puncturing kit: deterministic polynomial-time constructions with the functionality of eqs. (64), (67), outputs of one common size for replacement circuits of bounded size, correlated puncturing with b_B = b_C = 0 (resp. 1) equal to the padded base circuit (resp. GenPuncture); reason: the paper treats these circuits as canonical; Lemma 9's proof uses the two identities
--   - reading: "Π satisfies …" with "the supported circuit class understood to contain the base circuits and the punctured/programmed circuits, padded to a common size" (p. 92) → Π is a (QPT, well-formed) UPO scheme correct on the class's circuits padded to the kit's common size; reason: the conventions of §11
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Theorem 28, p. 95

import Mathlib
import Definitions.hex_31.hex_b4.Def_DecCosetMoE_CP

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Theorem 28 (Unpredictability-style copy protection from UPO)** (arXiv:2608.18841v2,
Theorem 28, p. 95). Let `D_X` be the joint distribution induced by `Samp_CP`, let the output length
`m = ℓout ∈ ω(log λ)`, and let `Circ` be two-point unpredictability-style puncturable with respect
to `(D_Circ, Samp_CP)` (Definition 42, via `Puncture`). If the UPO scheme `Π` (for the class's
circuits padded to a common size) satisfies `D_X`-generalized UPO security — with the generalized
puncturing that first applies `Puncture` and then programs `μ_B(x_B)` and `μ_C(x_C)` (p. 92) —
then `CP_Π` satisfies unpredictability-style copy-protection security with respect to
`(D_Circ, Samp_CP)` (Definition 25). -/
theorem theorem_28 (G : GateSet) (K : KeyedClass) (hK : K.PolySize) (Dk Samp : QAlg G)
    (hDk : ∀ lam, ∀ k ∈ (Dk.outDist noO (unary lam)).support, k ∈ K.keys lam)
    (hSamp : ∀ lam, ∀ ω ∈ (Samp.outDist noO (unary lam)).support, ω = tup [comp ω 0, comp ω 1] ∧
      (comp ω 0).length = K.lin lam ∧ (comp ω 1).length = K.lin lam)
    (hm : SuperLog K.lout) (punct : BCirc → List Str → BCirc) (sz : ℕ → ℕ)
    (hpunct : UnpPuncturable G K Dk Samp punct sz)
    (U : UPOScheme) (P : PunctKit) (hP : P.Valid K.lin) (hfit : P.Fits K) (hPs : PolyBounded P.size)
    (hkit : KitFromPunct P punct) (hU : U.IsUPO G (paddedClass K P))
    (hgen : GenUPOSecure G U K P (jointDX Samp)) :
    UnpCPSecure G false (cpPi U P) K Dk Samp := by sorry

end DecCosetMoE
