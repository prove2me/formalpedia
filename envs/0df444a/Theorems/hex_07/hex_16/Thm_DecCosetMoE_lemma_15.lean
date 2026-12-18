-- Prove2me | Theorems.hex_07.hex_16.Thm_DecCosetMoE_lemma_15
-- name    : DecCosetMoE.lemma_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:06:45.862398+00:00
-- url     : https://prove2.me/theorems/07169500-909b-50b5-89c6-2145beb331c5
-- title:
--   Lemma 15 (Correctness of the §10.1 UPO construction)
-- statement:
--   The UPO construction of §10.1 is perfectly correct: for every perfectly correct obfuscator, every puncturable PRF whose outputs have length $\ell_{out}$, every $n$ and every valid choice of the programs, $\mathrm{Eval}(\mathrm{Obf}(1^\lambda,C),x)$ outputs $C(x)$ with probability one for every circuit $C:\{0,1\}^{\ell_{in}}\to\{0,1\}^{\ell_{out}}$ and every input $x$.
--
--   Differences from the source:
--   - encoding: classical circuits and their descriptions → the published Boolean circuits PPADSIS.SubexpSIS.Circuit with their injective encoding; subspaces given to algorithms by their reduced row echelon basis; reason: no instance changes
--   - generalization: the canonical circuits P_{A+s} (and P_{m,r}, Q_0, Q_1) → any deterministic polynomial-time circuit construction with that functionality and a size depending only on λ (and the hard-coded circuits' sizes); reason: the paper fixes no circuit; the canonical one is an instance
--   - generalization: n := ⌈λ^c/3⌉ and the class C → every n(λ) and every circuit from {0,1}^{ℓin} to {0,1}^{ℓout}; reason: correctness does not depend on n or on the circuit
--   - generalization: post-quantum iO and the puncturable PRF of [ABH+26] → any perfectly correct obfuscator and any PRF with ℓout-bit outputs; reason: correctness uses only these properties
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Lemma 15, p. 83

import Mathlib
import Definitions.hex_31.hex_b4.Def_DecCosetMoE_CP

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Lemma 15 (Correctness)** (arXiv:2608.18841v2, Lemma 15, p. 83). The UPO construction of §10.1
is perfectly correct: `Eval(Obf(1^λ, C), x)` outputs `C(x)` with probability one, for every circuit
`C : {0,1}^{ℓin} → {0,1}^{ℓout}` and input `x` (for every perfectly correct obfuscator, every
puncturable PRF with `ℓout`-bit outputs, every `n` and every valid choice of the programs). -/
theorem lemma_15 (O : Obfuscator) (hO : ObfCorrect O) (F : PPRF) (n lin lout : ℕ → ℕ)
    (hF : ∀ lam, ∀ K ∈ (pptDist F.gen (unary lam)).support, ∀ x : Str, x.length = lin lam →
      (F.eval (pair K x)).length = lout lam)
    (mem : MemBuilder) (sz : ℕ → ℕ) (qb : QBuilder) (hmem : mem.Valid sz)
    (hqb : qb.Valid F n lin lout) :
    (upoConstr O F n mem qb).PerfectlyCorrect (allCircs lin lout) := by sorry

end DecCosetMoE
