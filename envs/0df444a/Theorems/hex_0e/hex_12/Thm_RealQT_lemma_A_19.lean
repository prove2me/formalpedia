-- Prove2me | Theorems.hex_0e.hex_12.Thm_RealQT_lemma_A_19
-- name    : RealQT.lemma_A_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:38.554642+00:00
-- url     : https://prove2.me/theorems/0e12269f-342b-5277-943c-a4f736fa35b2
-- title:
--   Lemma A.19 — $\tau^{(n)}\circ\bar\Gamma^{(n)}$ is a unital $\ast$-homomorphism with the same traces (corrected: sign of Definition A.18; (59))
-- statement:
--   Let $n\ge1$ and let $\tau^{(n)}$ be the relocalisation map at any site $j$ (Definition A.18, sign-repaired). The map $\tau^{(n)}\circ\bar\Gamma^{(n)}$ is real-linear, multiplicative and sends $A^\dagger$ to the transpose (a $\ast$-algebra homomorphism), preserves positive semidefiniteness, is unital,
--
--   $$
--   (\tau^{(n)}\circ\bar\Gamma^{(n)})\{\mathbb 1_d\}=\mathbb 1_{2^nd},
--   $$
--
--   and for all complex $A,B$
--
--   $$
--   \operatorname{tr}\big[\bar\Gamma^{(n)}\{A\}\,\bar\Gamma^{(n)}\{B\}\big]=\operatorname{tr}\big[\bar\Gamma^{(n)}\{A\}\,(\tau^{(n)}\circ\bar\Gamma^{(n)})\{B\}\big].
--   $$
--
--   Relocalised effects therefore sum to the identity and still give the right statistics on QT-image states.
--
--   Differences from the source:
--   - correction: Definition A.18 with $+\tfrac12\bar J^{(n)}_d$ in the second partial trace → the sign-repaired $\tau^{(n)}$ ($-\tfrac12\bar J^{(n)}_d$); reason: with the printed sign $\tau^{(n)}(\bar\Gamma^{(n)}\{B\})=I^{\otimes n}\otimes\operatorname{Re}B-J_{X_j}\otimes\operatorname{Im}B$ and (60) fails ($n=3$, $d=2$, random $A,B$: $-1.257$ vs $-1.992$); the proof's eq. (61) uses the $+$ form, which the repaired sign gives
--   - correction: (59) printed as $\bar\Gamma^{(n)}\{\mathbb 1_d\}=\mathbb 1_{2^nd}$ → $(\tau^{(n)}\circ\bar\Gamma^{(n)})\{\mathbb 1_d\}=\mathbb 1_{2^nd}$; reason: the printed equation contradicts (25b); the sentence ('it is unital') is about $\tau^{(n)}\circ\bar\Gamma^{(n)}$
--   - reading: $\tau^{(n)}$ (site unspecified; the proof uses $X_1$) → every site $j$; reason: Definition A.18 is stated for a given site; the claim holds for each
--   - encoding: $\cong$ (phase factors moved to the left) → equality in the phase-left layout, rows indexed by $\{0,1\}^n\times\iota$; reason: the source's identification made explicit
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 40 (PDF p. 40), Lemma A.19, eqs. (59)–(60)

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma
import Definitions.hex_2d.hex_85.Def_RealQT_reloc

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Lemma A.19** (eqs. (59)–(60), p. 40; with the sign-repaired `τ⁽ⁿ⁾` of Definition A.18 and (59)
read for `τ⁽ⁿ⁾ ∘ Γ̄⁽ⁿ⁾`). For `n ≥ 1` and any site `j`, the map `τ⁽ⁿ⁾_j ∘ Γ̄⁽ⁿ⁾` is a real-linear,
multiplicative, transpose-compatible (∗-algebra homomorphism), positive-semidefiniteness preserving
and unital map, `(τ⁽ⁿ⁾ ∘ Γ̄⁽ⁿ⁾){1_d} = 1_{2ⁿd}` (59), and for all complex `A, B`:
`tr[Γ̄⁽ⁿ⁾{A} Γ̄⁽ⁿ⁾{B}] = tr[Γ̄⁽ⁿ⁾{A} (τ⁽ⁿ⁾ ∘ Γ̄⁽ⁿ⁾){B}]` (60). -/
theorem lemma_A_19 (n : ℕ) (hn : 1 ≤ n) (j : Fin n) {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∀ (A B : Matrix ι ι ℂ) (a b : ℝ),
      reloc n j (nGamma n (a • A + b • B)) = a • reloc n j (nGamma n A) + b • reloc n j (nGamma n B)) ∧
    (∀ A B : Matrix ι ι ℂ,
      reloc n j (nGamma n (A * B)) = reloc n j (nGamma n A) * reloc n j (nGamma n B)) ∧
    (∀ A : Matrix ι ι ℂ, reloc n j (nGamma n Aᴴ) = (reloc n j (nGamma n A))ᵀ) ∧
    (∀ A : Matrix ι ι ℂ, A.PosSemidef → (reloc n j (nGamma n A)).PosSemidef) ∧
    reloc n j (nGamma n (1 : Matrix ι ι ℂ)) = 1 ∧
    (∀ A B : Matrix ι ι ℂ,
      (nGamma n A * nGamma n B).trace = (nGamma n A * reloc n j (nGamma n B)).trace) := by sorry

end RealQT
