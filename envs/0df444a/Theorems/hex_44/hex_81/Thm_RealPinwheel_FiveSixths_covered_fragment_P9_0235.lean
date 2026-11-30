-- Prove2me | Theorems.hex_44.hex_81.Thm_RealPinwheel_FiveSixths_covered_fragment_P9_0235
-- name    : RealPinwheel.FiveSixths.covered_fragment_P9_0235
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T06:36:03.578514+00:00
-- url     : https://prove2.me/theorems/4481a5ee-20e1-4d03-b1df-1bc315eb2e3e
-- title:
--   Real-domain coverage fragment F_P9_0235
-- statement:
--   Let $R_\Gamma$ be the real density vectors satisfying this fragment's finite context of strict and non-strict coordinate restrictions, together with the initial ordering, positivity, and density or potential bound. Every such vector belongs to an annotated box of the source certificate family:
--
--    $$R_\Gamma\subseteq\bigcup_{j<N}B_j.$$
--
--    The conclusion is coverage over arbitrary real vectors. The root context has no extra coordinate restrictions and therefore covers the entire density or potential domain. Child contexts partition this domain by exact complementary coordinate inequalities.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate family P9; arithmetic validation of a fragment of the real-domain covering proof.

import Definitions.hex_5a.hex_77.Def_RealPinwheel_FiveSixths_LinearFragment
import Definitions.hex_e5.hex_f1.Def_RealPinwheel_FiveSixths_CodeFunctionP9
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.covered_fragment_P9_0235 (d : Fin 9 → ℝ) (hΓ : ∀ a ∈ ((complementAtom (upperAtom (⟨2, by decide⟩ : Fin 9) 11 102 false)) :: (complementAtom (upperAtom (⟨5, by decide⟩ : Fin 9) 3 40 false)) :: (complementAtom (upperAtom (⟨8, by decide⟩ : Fin 9) 1 20 false)) :: (upperAtom (⟨3, by decide⟩ : Fin 9) 1 10 true) :: (complementAtom (upperAtom (⟨4, by decide⟩ : Fin 9) 4 45 false)) :: (upperAtom (⟨6, by decide⟩ : Fin 9) 7 90 false) :: (complementAtom (upperAtom (⟨7, by decide⟩ : Fin 9) 8 135 false)) :: (upperAtom (⟨0, by decide⟩ : Fin 9) 8 45 false) :: (complementAtom (upperAtom (⟨7, by decide⟩ : Fin 9) 1 40 false)) :: (complementAtom (upperAtom (⟨6, by decide⟩ : Fin 9) 1 20 false)) :: (upperAtom (⟨4, by decide⟩ : Fin 9) 1 10 false) :: (upperAtom (⟨2, by decide⟩ : Fin 9) 1 8 false) :: (complementAtom (upperAtom (⟨1, by decide⟩ : Fin 9) 4 27 true)) :: (complementAtom (upperAtom (⟨5, by decide⟩ : Fin 9) 1 18 false)) :: (complementAtom (upperAtom (⟨4, by decide⟩ : Fin 9) 1 14 false)) :: (complementAtom (upperAtom (⟨3, by decide⟩ : Fin 9) 1 13 false)) :: (complementAtom (upperAtom (⟨2, by decide⟩ : Fin 9) 13 138 false)) :: (complementAtom (upperAtom (⟨1, by decide⟩ : Fin 9) 7 68 false)) :: (upperAtom (⟨0, by decide⟩ : Fin 9) 7 34 false) :: (complementAtom (upperAtom (⟨0, by decide⟩ : Fin 9) 11 96 false)) :: initialAtoms 9 8 : List (LinearAtom 9)), a.Holds d) :
    ∃ j : Fin 7968, codeBox (codeFunctionP9 j.val) d := by sorry
