-- Prove2me | Theorems.hex_38.hex_5c.Thm_PermLimits_Existence_convergences_equivalent
-- name    : PermLimits.Existence.convergences_equivalent
-- status  : Proved
-- author  : @mikedeng1
-- created : 2026-09-27T14:02:13.854558+00:00
-- url     : https://prove2.me/theorems/385c8977-0885-4a76-ba82-68232fdf39d2
-- title:
--   Lemma 5.3: $Z_n\Rightarrow Z\iff Z_n\xrightarrow{\square}Z\iff Z_n\xrightarrow{t}Z$
-- statement:
--   Let $Z,Z_1,Z_2,\dots$ be limit permutations. The three notions of convergence of Definition 5.2 are equivalent:
--   $$Z_n\Rightarrow Z\iff Z_n\xrightarrow{\square}Z\iff Z_n\xrightarrow{t}Z .$$
--
--   Weak convergence of the associated random points, convergence in rectangular distance, and convergence of all pattern densities are therefore one notion on $\mathcal Z$. Combined with compactness of the space of laws on the square, this is the engine of the existence proof.
--
--   **Formalization Note** The chain of equivalences is stated as the conjunction of two equivalences.
-- source:
--   Hoppen, Kohayakawa, Moreira, Ráth, Sampaio, Limits of permutation sequences, arXiv:1103.5844v2, https://arxiv.org/abs/1103.5844v2, p. 16, Definition 5.2 and Lemma 5.3

import Mathlib
import Definitions.hex_b6.hex_55.Def_PermLimits_Shared_LimitPermutation
import Definitions.hex_8a.hex_da.Def_PermLimits_Shared_LimitConvergence
open PermLimits.Shared

namespace PermLimits.Existence

open unitInterval

/-- **Lemma 5.3** (Hoppen et al., *Limits of permutation sequences*, arXiv:1103.5844v2, p. 16).
Let `Z, Z₁, Z₂, …` be limit permutations. The three notions of convergence of Definition 5.2 are
equivalent: `Z_n ⇒ Z ⟺ Z_n →□ Z ⟺ Z_n →ᵗ Z`.

**Formalization Note.** The chain of equivalences is the conjunction of two `↔`. -/
theorem convergences_equivalent (Zs : ℕ → I → I → ℝ) (Z : I → I → ℝ)
    (hZs : ∀ n, IsLimitPerm (Zs n)) (hZ : IsLimitPerm Z) :
    (WeakConv Zs Z ↔ RectConv Zs Z) ∧ (RectConv Zs Z ↔ DensityConv Zs Z) := by sorry

end PermLimits.Existence
