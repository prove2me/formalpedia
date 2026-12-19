-- Prove2me | Theorems.hex_39.hex_a8.Thm_Sublemma_MO_mo_45330
-- name    : Sublemma.MO.mo_45330
-- status  : Disproved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:00:48.467088+00:00
-- url     : https://prove2.me/theorems/39a86706-1043-5993-9262-f83d774dbc59
-- title:
--   Orthogonal representations versus orthogonal matrix representations of graphs
-- statement:
--   # Orthogonal representations versus orthogonal matrix representations of graphs
--
--   Source: https://mathoverflow.net/questions/45330
--   Credit: Sudharsan Rajendiran
--
--   An orthogonal representation of a graph `G` on vertices `1, ..., n` is an assignment of complex
--   unit vectors `v₁, ..., vₙ` to the vertices such that `⟨vᵢ, vⱼ⟩ = 0` if and only if `{i, j} ∈ E(G)`.
--   An orthogonal matrix representation of `G` is an assignment of unitary matrices `U₁, ..., Uₙ`
--   such that `[Uᵢ† Uⱼ]_{k,k} = 0` for every `k` if and only if `{i, j} ∈ E(G)`. The question asks:
--   is it true that if there is an orthogonal representation of a certain dimension then there is
--   always an orthogonal matrix representation of the same dimension? We state the affirmative answer.
--
--   Conventions: `G : SimpleGraph (Fin n)`, dimension `d`; vectors are `v i : Fin d → ℂ` with
--   `⟨x, y⟩ = Σ_k conj(x k) * y k`; unitary matrices are elements of `Matrix.unitaryGroup (Fin d) ℂ`,
--   and `Uᵢ†` is `star`. The conditions are imposed for pairs of distinct vertices `i ≠ j`
--   (for `i = j` both sides are automatically false). The question uses the if-and-only-if versions
--   of both definitions.
-- source:
--   https://mathoverflow.net/questions/45330

import Mathlib
import Definitions.hex_0b.hex_06.Def_Sublemma_Rem_mo_45330

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_45330 :
    ∀ (n d : ℕ) (G : SimpleGraph (Fin n)),
      (∃ v : Fin n → Fin d → ℂ, IsOrthRep G v) →
        ∃ U : Fin n → Matrix.unitaryGroup (Fin d) ℂ, IsOrthMatRep G U := by sorry
end Sublemma.MO
