-- Prove2me | Theorems.hex_13.hex_9a.Thm_DistMonogamy_lemma_3
-- name    : DistMonogamy.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:50:08.734077+00:00
-- url     : https://prove2.me/theorems/139a4946-c9bf-544c-93a6-2c2ef11d6c54
-- title:
--   Lemma 3: the tensor product of two $(p,q)$-extendible states is $(p,q)$-extendible
-- statement:
--   Let $1\le q\le p$. If $\rho_{AB}$ is $(p,q)$-extendible (on $B$) and $\tau_{CD}$ is $(p,q)$-extendible (on $D$), then $\rho_{AB}\otimes\tau_{CD}$, regarded as a state on $(A\otimes C)\otimes(B\otimes D)$, is $(p,q)$-extendible on $B\otimes D$.
--
--   Differences from the source:
--   - reading: Definition 2: (p,q)-extendible 'with p ≥ q', processed q-subsets S ⊆_q [p+q] → 1 ≤ q and q ≤ p; reason: Definition 2 is stated for p ≥ q, and its q-subsets are the processed groups of extension systems, so q ≥ 1 (the paper's k-extendibility is the case (k−1, 1))
--   - encoding: (p,q)-extension with arbitrary finite-dimensional B_i (Definition 2) → PQExtendible with B_i = ℂ^{m i}, m arbitrary; reason: every finite-dimensional system is ℂ^m for some m
--   - encoding: ρ_AB ⊗ τ_CD as a state of (AC)(BD) → tensorStates ρ τ on (A × C) × (B × D); reason: the canonical reordering of the four factors
-- source:
--   Ahmed and Smith, arXiv:2607.08591v2, Lemma 3, p. 2

import Mathlib
import Definitions.hex_5d.hex_a2.Def_DistMonogamy_Extendible

set_option autoImplicit false

namespace DistMonogamy

/-- Lemma 3, arXiv:2607.08591v2, p. 2. The tensor product of two `(p,q)`-extendible states is
`(p,q)`-extendible: if `ρ_{AB}` is `(p,q)`-extendible on `B` and `τ_{CD}` on `D`, then
`ρ_{AB} ⊗ τ_{CD}`, as a state on `(A ⊗ C) ⊗ (B ⊗ D)`, is `(p,q)`-extendible on `B ⊗ D`. -/
theorem lemma_3 (p q : ℕ) (hq : 1 ≤ q) (hqp : q ≤ p) {A B C D : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [Fintype C] [DecidableEq C] [Fintype D]
    (ρ : Matrix (A × B) (A × B) ℂ) (τ : Matrix (C × D) (C × D) ℂ)
    (hρ : PQExtendible p q ρ) (hτ : PQExtendible p q τ) :
    PQExtendible p q (tensorStates ρ τ) := by sorry

end DistMonogamy
