-- Prove2me | Theorems.hex_1b.hex_18.Thm_Sawin2026_Slopes_gramR_fischer
-- name    : Sawin2026.Slopes.gramR_fischer
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T16:37:25.877927+00:00
-- url     : https://prove2.me/theorems/1b18f7a7-d090-5c34-972c-4e5ba97b838a
-- title:
--   Fischer's inequality for Gram determinants (submodularity of the squared covolume)
-- statement:
--   Let $C\in\mathbb R^{a\times d}$, $P\in\mathbb R^{b\times d}$, $Q\in\mathbb R^{c\times d}$ be real matrices (row index sets arbitrary finite types), and write $[X;Y]$ for the matrix whose rows are those of $X$ followed by those of $Y$. With $G(M)=\det(MM^{\mathsf T})$,
--   $$G([C;P;Q])\,G(C)\;\le\;G([C;P])\,G([C;Q]).$$
--   No independence is assumed (if the rows of $[C;P;Q]$ are dependent the left side is $0$).
--
--   Read with $C$ a basis of $\Lambda_1\cap\Lambda_2$, $[C;P]$ a basis of $\Lambda_1$ and $[C;Q]$ a basis of $\Lambda_2$, this is the submodularity of the log covolume of lattices, the input to slope (Harder-Narasimhan) arguments that Sawin's reformulation of Theorem C points to. It is the Gram-matrix case of the classical Hadamard-Fischer inequality; it is not Theorem C.
-- source:
--   K. Pratt, GRH from A, B, C (note, Dec 2026), https://mathdept.byu.edu/~kpratt/grh_from_abc_high_level_overview.pdf, Section 4, Theorem 4.1 (C); W. Sawin, replies to that note on the GRH Polymath Zulip, channel 'overall structure', topic 'GRH from A, B, C' (Dec 2026)

import Definitions.hex_9b.hex_e8.Def_Sawin2026_Slopes
open Matrix

namespace Sawin2026.Slopes

theorem gramR_fischer {d : ℕ} {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (C : Matrix α (Fin d) ℝ) (P : Matrix β (Fin d) ℝ)
    (Q : Matrix γ (Fin d) ℝ) :
    gramR (fromRows (fromRows C P) Q) * gramR C ≤ gramR (fromRows C P) * gramR (fromRows C Q) := by sorry

end Sawin2026.Slopes
