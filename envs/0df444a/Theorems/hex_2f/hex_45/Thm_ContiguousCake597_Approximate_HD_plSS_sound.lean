-- Prove2me | Theorems.hex_2f.hex_45.Thm_ContiguousCake597_Approximate_HD_plSS_sound
-- name    : ContiguousCake597.Approximate.HD.plSS_sound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:07:29.266894+00:00
-- url     : https://prove2.me/theorems/2f45521b-73dd-5d46-8a6b-5fe5bbee872b
-- title:
--   PL decoding: StrongSperner solutions give panchromatic cubes
-- statement:
--   Let $C$ be a 3D colouring that satisfies the Sperner boundary rule, and let $X$ be a StrongSperner solution of its piecewise-linear refinement with factor $64$. Then some $x\in X$ has a panchromatic unit cube at its coarse point $\min(\lfloor (x_i-1)/64\rfloor, L_i-1)$.
--
--   The proof bounds the displacement. A fine step changes each component of $G$ by at most $2$, so across the cell of $X$ each component varies by at most $6$. Because every label is covered, this gives $|G_i|\le 6$ for all $i$. If some colour were missing from the Kuhn vertices, the colour weights, which sum to $64>42$, would force some $|G_i|>6$.
-- source:
--   Deligkas–Fearnley–Hollender–Melissourgos, arXiv:2209.15149v3, §3.1 (StrongSperner, Theorem 3.1 cited from DSZ21; Remark 3: End-of-Line → Sperner via Chen–Deng embedding); cited in Kawase–Roy–Sanpui STOC 2027 #597 §3

import Definitions.hex_de.hex_40.Def_ContiguousCake597_Approximate_HDPL

namespace ContiguousCake597.Approximate.HD

theorem plSS_sound (C : ColInst) (h : C.Valid) (X : List (Fin 3 → ℕ)) (hX : (plSS C).Sol X) :
    ∃ x ∈ X, C.PanCube (plCoarse C x) := by sorry

end ContiguousCake597.Approximate.HD
