-- Prove2me | Theorems.hex_07.hex_fb.Thm_CityLyu_masks_of_bound
-- name    : CityLyu.masks_of_bound
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:45.375371+00:00
-- url     : https://prove2.me/theorems/07fbae2b-cb21-5cfd-a922-2c3b2b35afe8
-- title:
--   Masking parameter $\beta=d\kappa$ for secrets with entries in $[-d,d]$
-- statement:
--   Let $S\in\mathbb{Z}^{m\times k}$ with $|S_{ij}|\le d$ for all $i,j$. Then $\|Sc\|_\infty\le d\kappa$ for every challenge $c\in\{-1,0,1\}^k$ with $\sum_i|c_i|\le\kappa$; that is, the masking condition holds with $\beta=d\kappa$.
-- source:
--   cf. V. Lyubashevsky, Lattice Signatures Without Trapdoors, EUROCRYPT 2012, https://eprint.iacr.org/2011/537 — the bound on $\|Sc\|$ used to set the rejection parameters (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_89.hex_c4.Def_CityLyu

open Finset

/-- If every entry of the secret `S` has absolute value at most `d`, then `‖S c‖∞ ≤ d κ` for every
challenge `c` (ternary, `‖c‖₁ ≤ κ`); so `β = d κ` is a valid masking parameter. -/
theorem CityLyu.masks_of_bound {m k : ℕ} (d κ : ℕ) (S : Matrix (Fin m) (Fin k) ℤ)
    (hS : ∀ i j, |S i j| ≤ (d : ℤ)) :
    CityLyu.Masks S κ ((d : ℤ) * κ) := by sorry
