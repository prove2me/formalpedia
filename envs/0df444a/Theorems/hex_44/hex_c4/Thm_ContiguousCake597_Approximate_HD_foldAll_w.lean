-- Prove2me | Theorems.hex_44.hex_c4.Thm_ContiguousCake597_Approximate_HD_foldAll_w
-- name    : ContiguousCake597.Approximate.HD.foldAll_w
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:14:33.491075+00:00
-- url     : https://prove2.me/theorems/44c4d23e-573e-4487-a2fe-b7c2ac6d30e3
-- title:
--   Folded instances have all widths 8
-- statement:
--   For every StrongSperner instance $I$ satisfying the boundary conditions, every width of the folded instance $\mathrm{fold}(I)$ equals $8$.
-- source:
--   Snake embedding of Deligkas–Fearnley–Hollender–Melissourgos, Constant inapproximability for PPA, arXiv:2201.10011 (STOC 2022), §4 (folding a dimension into a width-8 snake), adapted from Tucker to StrongSperner labelings; used by DFHM arXiv:2209.15149 Remark 3 (StrongSperner hardness for small M)

import Definitions.hex_aa.hex_38.Def_ContiguousCake597_Approximate_HDFold

namespace ContiguousCake597.Approximate.HD

theorem foldAll_w (I : SSInst) (h : I.Boundary) : ∀ i, (foldAll I).w i = 8 := by sorry

end ContiguousCake597.Approximate.HD
