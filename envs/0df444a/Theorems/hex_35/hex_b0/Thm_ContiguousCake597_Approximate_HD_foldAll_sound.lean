-- Prove2me | Theorems.hex_35.hex_b0.Thm_ContiguousCake597_Approximate_HD_foldAll_sound
-- name    : ContiguousCake597.Approximate.HD.foldAll_sound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:14:34.391359+00:00
-- url     : https://prove2.me/theorems/35b0c162-ef07-4753-97e0-e5f740251ce0
-- title:
--   Unfolding maps solutions to solutions
-- statement:
--   Let $I$ satisfy the StrongSperner boundary conditions, and let $X$ be a solution of $\mathrm{fold}(I)$, i.e. pairwise $\ell_\infty$-close in-box points covering both labels in every coordinate. Then the image of $X$ under the unfolding map is a solution of $I$.
--
--   The key fact is a window lemma for the snake. Every $2\times2$ window of the $(j,m)$-plane on which the new label $\sigma$ is not constant contains no cap cell, and its band cells map to old coordinates spanning at most $1$.
-- source:
--   Snake embedding of Deligkas–Fearnley–Hollender–Melissourgos, Constant inapproximability for PPA, arXiv:2201.10011 (STOC 2022), §4 (folding a dimension into a width-8 snake), adapted from Tucker to StrongSperner labelings; used by DFHM arXiv:2209.15149 Remark 3 (StrongSperner hardness for small M)

import Definitions.hex_aa.hex_38.Def_ContiguousCake597_Approximate_HDFold

namespace ContiguousCake597.Approximate.HD

theorem foldAll_sound (I : SSInst) (h : I.Boundary) (X : List (Fin (foldAll I).N → ℕ))
    (hX : (foldAll I).Sol X) : I.Sol (X.map (unfoldAll I)) := by sorry

end ContiguousCake597.Approximate.HD
