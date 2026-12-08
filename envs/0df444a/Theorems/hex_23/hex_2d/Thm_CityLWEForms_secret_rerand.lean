-- Prove2me | Theorems.hex_23.hex_2d.Thm_CityLWEForms_secret_rerand
-- name    : CityLWEForms.secret_rerand
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:53.789975+00:00
-- url     : https://prove2.me/theorems/232d46e7-3a6f-5367-8589-0f5b65062c37
-- title:
--   Secret re-randomisation: uniform-secret LWE reduces to LWE with any secret distribution
-- statement:
--   Throughout, $q\ge1$ is a modulus, an **instance** is a pair $(A,b)\in\mathbb Z_q^{m\times n}\times\mathbb Z_q^m$, a distribution is the image of uniform coins from a nonempty finite set, and $\mathrm{Adv}^{\mathrm{lwe}}_{m,\sigma,\chi}(D)$ is the absolute difference between the acceptance probabilities of a distinguisher $D$ (an arbitrary function of finite uniform coins and an instance) on $(A,As+e)$, with $A$ uniform, $s\leftarrow\sigma$, $e\leftarrow\chi^m$, and on a uniform pair $(A,u)$.
--
--   Let $\mathsf{rerandRed}\,D$ be the distinguisher that draws a fresh uniform $s'\in\mathbb Z_q^n$ as part of its coins and runs $D$ on $(A,\,b+As')$. For every secret distribution $\sigma$ on $\mathbb Z_q^n$, every error distribution $\chi$ on $\mathbb Z_q$ and every distinguisher $D$,
--
--   $$
--   \mathrm{Adv}^{\mathrm{lwe}}_{m,\sigma,\chi}(\mathsf{rerandRed}\,D)=\mathrm{Adv}^{\mathrm{lwe}}_{m,\mathrm{unif},\chi}(D).
--   $$
--
--   Hence a distinguisher for uniform-secret LWE yields, with no loss, a distinguisher for LWE with any other secret distribution: the uniform secret is the hardest case.
--
--   **Formalization Note** The reduction `rerandRed` is a fixed function defined in the definition file; its coin type is $C\times\mathbb Z_q^n$ where $C$ is the coin type of $D$. There is no efficiency notion.
-- source:
--   Folklore; cf. O. Regev, On lattices, learning with errors, random linear codes, and cryptography, STOC 2005, https://doi.org/10.1145/1060590.1060603 and B. Applebaum, D. Cash, C. Peikert, A. Sahai, Fast cryptographic primitives and circular-secure encryption based on hard learning problems, CRYPTO 2009, https://doi.org/10.1007/978-3-642-03356-8_35 (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_78.hex_c8.Def_CityLWEForms

open Matrix

namespace CityLWEForms

/-- Secret re-randomisation. For every secret distribution `σ`, the fixed reduction
`rerandRed` (add `A s'` for a fresh uniform `s'`) turns a distinguisher `D` for
uniform-secret LWE into a distinguisher for `σ`-secret LWE with exactly the same advantage. -/
theorem secret_rerand {q n m : ℕ} [NeZero q] {C : Type} [Fintype C]
    (σ : Dist (Fin n → ZMod q)) (χ : Dist (ZMod q)) (D : C → Inst q n m → Bool) :
    advLWE σ χ (rerandRed D) = advLWE (Dist.unif (Fin n → ZMod q)) χ D := by sorry

end CityLWEForms
