-- Prove2me | Theorems.hex_41.hex_e8.Thm_CityLWEForms_drop_samples
-- name    : CityLWEForms.drop_samples
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:50.218836+00:00
-- url     : https://prove2.me/theorems/41e87772-07b9-5560-8d4a-71c74c4df03d
-- title:
--   Dropping samples: LWE with $m+m'$ samples reduces to LWE with $m$ samples
-- statement:
--   Throughout, $q\ge1$ is a modulus, an **instance** is a pair $(A,b)\in\mathbb Z_q^{m\times n}\times\mathbb Z_q^m$, a distribution is the image of uniform coins from a nonempty finite set, and $\mathrm{Adv}^{\mathrm{lwe}}_{m,\sigma,\chi}(D)$ is the absolute difference between the acceptance probabilities of a distinguisher $D$ (an arbitrary function of finite uniform coins and an instance) on $(A,As+e)$, with $A$ uniform, $s\leftarrow\sigma$, $e\leftarrow\chi^m$, and on a uniform pair $(A,u)$.
--
--   Let $D$ be a distinguisher for $m$-sample instances and let $\mathsf{dropRed}_{m'}D$ be the distinguisher for $(m+m')$-sample instances that runs $D$ on the first $m$ rows of $A$ and the first $m$ entries of $b$. For all $\sigma$, $\chi$ and $D$,
--
--   $$
--   \mathrm{Adv}^{\mathrm{lwe}}_{m+m',\sigma,\chi}(\mathsf{dropRed}_{m'}D)=\mathrm{Adv}^{\mathrm{lwe}}_{m,\sigma,\chi}(D).
--   $$
--
--   This is the monotonicity of LWE in the number of samples, used whenever a reduction consumes fewer samples than it is given.
--
--   **Formalization Note** The first $m$ of the $m+m'$ rows are selected with `Fin.castAdd`.
-- source:
--   Folklore (monotonicity in the number of samples); cf. O. Regev, On lattices, learning with errors, random linear codes, and cryptography, STOC 2005, https://doi.org/10.1145/1060590.1060603 (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_78.hex_c8.Def_CityLWEForms

open Matrix

namespace CityLWEForms

/-- Sample-count monotonicity. A distinguisher `D` for `m` samples, run on the first `m` of
`m + m'` samples (`dropRed`), has exactly the same advantage. -/
theorem drop_samples {q n m : ℕ} [NeZero q] {C : Type} [Fintype C] (m' : ℕ)
    (σ : Dist (Fin n → ZMod q)) (χ : Dist (ZMod q)) (D : C → Inst q n m → Bool) :
    advLWE σ χ (dropRed m' D) = advLWE σ χ D := by sorry

end CityLWEForms
