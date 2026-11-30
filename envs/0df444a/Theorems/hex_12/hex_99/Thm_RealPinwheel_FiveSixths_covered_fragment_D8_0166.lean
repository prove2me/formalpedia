-- Prove2me | Theorems.hex_12.hex_99.Thm_RealPinwheel_FiveSixths_covered_fragment_D8_0166
-- name    : RealPinwheel.FiveSixths.covered_fragment_D8_0166
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T08:43:22.015878+00:00
-- url     : https://prove2.me/theorems/12991177-cb98-4ec5-8c7e-8c5c33bf3a65
-- title:
--   Real-domain coverage fragment D8 166
-- statement:
--   Let $R_\Gamma$ be the real vectors satisfying this fragment's strict and non-strict coordinate restrictions, positivity, ordering, and the initial density or potential bound. The source's annotated word boxes cover this region:
--
--   $$R_\Gamma\subseteq\bigcup_{j<N}B_j.$$
--
--   The exact arithmetic proof is independent of rationality of the real vector. Complementary coordinate cuts connect these fragments to the initial domain.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate family D8; exact real-domain coverage fragment.

import Definitions.hex_5a.hex_77.Def_RealPinwheel_FiveSixths_LinearFragment
import Definitions.hex_7f.hex_1d.Def_RealPinwheel_FiveSixths_CodeFunctionD8
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.covered_fragment_D8_0166 (d : Fin 8 → ℝ) (hΓ : ∀ a ∈ ((upperAtom (⟨4, by decide⟩ : Fin 8) 9 256 false) :: (complementAtom (upperAtom (⟨3, by decide⟩ : Fin 8) 2 19 true)) :: (complementAtom (upperAtom (⟨2, by decide⟩ : Fin 8) 1 6 true)) :: (upperAtom (⟨1, by decide⟩ : Fin 8) 2 9 false) :: (complementAtom (upperAtom (⟨3, by decide⟩ : Fin 8) 1 16 false)) :: (complementAtom (upperAtom (⟨1, by decide⟩ : Fin 8) 3 16 false)) :: (complementAtom (upperAtom (⟨2, by decide⟩ : Fin 8) 2 15 false)) :: (complementAtom (upperAtom (⟨2, by decide⟩ : Fin 8) 2 27 false)) :: (complementAtom (upperAtom (⟨1, by decide⟩ : Fin 8) 1 8 false)) :: (upperAtom (⟨0, by decide⟩ : Fin 8) 1 3 true) :: (complementAtom (upperAtom (⟨0, by decide⟩ : Fin 8) 1 4 true)) :: (complementAtom (upperAtom (⟨0, by decide⟩ : Fin 8) 2 15 false)) :: initialAtoms 8 8 : List (LinearAtom 8)), a.Holds d) :
    ∃ j : Fin 3725, codeBox (codeFunctionD8 j.val) d := by sorry
