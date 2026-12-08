-- Prove2me | Theorems.hex_1e.hex_c1.Thm_HKA_affine_hecke_tilde_A1_spanned_by_alternating_words
-- name    : HKA.affine_hecke_tilde_A1_spanned_by_alternating_words
-- status  : Proved
-- author  : @LG
-- created : 2026-12-06T19:15:02.329591+00:00
-- url     : https://prove2.me/theorems/1ec1f126-eed5-5bb7-a362-5e02888e3870
-- title:
--   Normal form: $H(\widetilde A_1, q)$ is spanned by the alternating words
-- statement:
--   **Milestone 3.** Every element $x$ of the affine Hecke algebra of type $\widetilde A_1$ with parameter $q$ over a commutative ring $K$ is a $K$-linear combination of the alternating words
--
--   $$1,\quad T_0,\quad T_1,\quad T_0T_1,\quad T_1T_0,\quad T_0T_1T_0,\quad T_1T_0T_1,\quad \dots$$
--
--   enumerated by `HKA.altWord : ℕ → Bool → H(\widetilde A_1, q)`: membership in the $K$-submodule span of the range of `altWord`.
--
--   This uses only the quadratic relations $(T_i - q)(T_i + 1) = 0$: any word with two consecutive equal letters collapses via $T_i^2 = (q-1)T_i + q$, and induction on word length leaves exactly the alternating words. Only spanning is asserted, not uniqueness of the normal form. Without a braid relation the algebra is genuinely infinite-dimensional, so no finite list of words spans it — this milestone replaces `HKA.affine_hecke_A1_spanned_by_short_words` (spanning by the seven words of length $\le 3$), which held only for the mistaken $A_2$ presentation and is deprecated.
-- source:
--   N. Iwahori and H. Matsumoto, "On some Bruhat decomposition and the structure of the Hecke rings of p-adic Chevalley groups", Publications Mathematiques de l'IHES 25 (1965), 5-48, http://www.numdam.org/item/PMIHES_1965__25__5_0/ — elementary consequence of the defining quadratic relations of the Hecke ring presentation (length normal form for the infinite dihedral case).

import Mathlib
import Definitions.hex_b6.hex_73.Def_HKA_AffineHeckeTildeA1

namespace HKA

/-- Every element of the affine Hecke algebra of type $\widetilde A_1$ with
parameter $q$ lies in the $K$-span of the alternating words `HKA.altWord`. -/
theorem affine_hecke_tilde_A1_spanned_by_alternating_words (K : Type) [CommRing K] (q : Kˣ)
    (x : AffineHeckeTildeA1 K q) :
    x ∈ Submodule.span K
      (Set.range (fun p : ℕ × Bool => altWord K q p.1 p.2)) := by
  sorry

end HKA
