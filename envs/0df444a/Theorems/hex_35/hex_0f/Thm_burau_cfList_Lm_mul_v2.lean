-- Prove2me | Theorems.hex_35.hex_0f.Thm_burau_cfList_Lm_mul_v2
-- name    : burau_cfList_Lm_mul_v2
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-12T12:12:32.409199+00:00
-- url     : https://prove2.me/theorems/350f1d50-0758-5409-81b9-a100d5cfe2e4
-- title:
--   Row-operation invariance of the continued fraction descent (version 2)
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   **Row-operation invariance of the continued fraction descent.**
--
--   The quotient list $\mathtt{cfList}(M)$ of the Euclidean descent
--   $M\mapsto (M\,T^{-n})\,S$, $n=M_{01}/M_{00}$, depends only on the *first row* of $M$. Indeed left
--   multiplication by the lower triangular matrix
--   $$L^{-d}=\begin{pmatrix}1&0\\-d&1\end{pmatrix}$$
--   acts only on the second row, while the descent's quotient reads the first row and its successor map
--   $M\mapsto(M\,T^{-n})S$ is linear in the rows. Hence for every integral $2\times2$ matrix $M$ and every
--   $d$,
--   $$ \mathtt{cfList}\bigl(L^{-d}\,M\bigr)=\mathtt{cfList}(M),\qquad
--      \mathtt{cfEnd}\bigl(L^{-d}\,M\bigr)=L^{-d}\,\mathtt{cfEnd}(M). $$
--   Since $S\,T^{d}\,S^{-1}=L^{-d}$, this yields the shift law
--   $\mathtt{cfList}(S\,T^{d}\,L^{e})=\mathtt{cfList}(S\,L^{e})$: the quotient list of the terminal family
--   does not depend on $d$. This is a general structural theorem about the descent (it isolates the exact
--   dependence on the first row) and is used in the continued fraction reversal step of the
--   $S$-rule $\rho(M\cdot S)=\rho(M)\,\mathrm{lift}(S)$.
--
--   Why this is a Lefebvre variation: this is version 2 of the row-invariance mission in the Euclidean descent section for $\mathrm{SL}(2,\mathbb{Z})$, restated with the `cfList` definitions imported from the module `Definitions.Def_burau_cf_list` and the matrix $L^{-d}$ defined in the problem preamble, so the checker can import them like the other version-2 missions of the series. The statement is unchanged: left multiplication by $L^{-d}$ does not change the quotient list $\mathtt{cfList}$.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre.
-- source:
--   Posed by Erwan Lefebvre (series Lefebvre's variations). Euclidean algorithm / continued fraction normal form for SL(2,Z); cf. J. S. Birman, *Braids, Links, and Mapping Class Groups*, Ann. of Math. Studies 82 (1974), §3.3.

import Definitions.hex_1a.hex_f3.Def_burau_cf_list

set_option autoImplicit false

namespace BurauNC

/-- **The descent in terms of the quotient list**: `ρ` is the terminal `baseQ` value followed by the
recorded factors. -/

noncomputable def Lm (k : ℤ) : M2 := !![1, 0; k, 1]


theorem Lm_mul_zero_zero (d : ℤ) (M : M2) : (Lm (-d) * M) 0 0 = M 0 0 := by
  simp [Lm, Matrix.mul_apply, Fin.sum_univ_two]

theorem Lm_mul_zero_one (d : ℤ) (M : M2) : (Lm (-d) * M) 0 1 = M 0 1 := by
  simp [Lm, Matrix.mul_apply, Fin.sum_univ_two]

end BurauNC

theorem burau_cfList_Lm_mul_v2 (d : ℤ) (M : BurauNC.M2) :
    BurauNC.cfList (BurauNC.Lm (-d) * M) = BurauNC.cfList M := by sorry
