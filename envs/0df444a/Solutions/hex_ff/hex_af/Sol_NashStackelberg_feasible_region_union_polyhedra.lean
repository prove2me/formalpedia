-- Prove2me | solution 1 for NashStackelberg.feasible_region_union_polyhedra
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:17:06.179057+00:00
-- url     : https://prove2.me/submissions/cd2721b3-996d-4e66-8472-67173fc319f2

import Mathlib
import Definitions.hex_5a.hex_cb.Def_NashStackelberg_NASP_F
import Definitions.hex_f9.hex_54.Def_NashStackelberg_NASP_rows
import Theorems.hex_80.hex_6f.Thm_NashStackelberg_theorem_4

open Matrix
namespace NashStackelberg

/-- **The player feasible region is the union of the complementarity polyhedra** (Carvalho,
Dragotto, Feijoo, Lodi & Sankaranarayanan, *When Nash Meets Stackelberg*, arXiv:1910.06452v6,
eq. (3), p.10, Definition 6 and the sentence after it, p.11:
"𝓕ⁱ is the finite union of all the complementarity polyhedra, i.e., 𝓕ⁱ = ⋃_{θⁱ∈{0,1}^{|𝓒ⁱ|}} 𝓟ⁱ(θⁱ)").

For every NASP `N` and player `i` there are polyhedra `Kθ = {x : A_θ x ≤ b_θ}`, one for each
binary vector `θ ∈ {0,1}^{|𝓒ⁱ|}`, whose union is `𝓕ⁱ`.

**Formalization Note.** `|𝓒ⁱ|` is `N.rows i`, the number of constraint rows of player `i`'s
followers (one complementarity condition each). The page's polyhedra `𝓟ⁱ(θ)` live in the space of
`(xⁱ, zⁱ)` of (3); the union is stated for their projections to `xⁱ`-space, which are polyhedra.
Polyhedra are written `{x | A *ᵥ x ≤ b}` (componentwise), possibly empty. -/
theorem _root_.solution {n : ℕ} (N : NASP n) (i : Fin n) :
    ∃ (m : (Fin (N.rows i) → Bool) → ℕ)
      (A : (θ : Fin (N.rows i) → Bool) → Matrix (Fin (m θ)) (N.Var i) ℝ)
      (b : (θ : Fin (N.rows i) → Bool) → Fin (m θ) → ℝ),
      N.F i = ⋃ θ, {x | A θ *ᵥ x ≤ b θ} := by
  first
  | exact ((((NashStackelberg.theorem_4 N)).1 i)).1
  | (intros; exact ((((NashStackelberg.theorem_4 N)).1 i)).1)
  | (apply NashStackelberg.theorem_4 <;> first | assumption | infer_instance)

end NashStackelberg
