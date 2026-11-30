-- Prove2me | Theorems.hex_02.hex_04.Thm_RealPinwheel_FiveSixths_covered_fragment_P9_0346
-- name    : RealPinwheel.FiveSixths.covered_fragment_P9_0346
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T06:34:53.542542+00:00
-- url     : https://prove2.me/theorems/02041f0e-a95f-49ce-bb1e-003b115b8647
-- title:
--   Real-domain coverage fragment P9 346
-- statement:
--   Let $R_\Gamma$ be the real vectors satisfying this fragment's strict and non-strict coordinate restrictions, positivity, ordering, and the initial density or potential bound. The source's annotated word boxes cover this region:
--
--   $$R_\Gamma\subseteq\bigcup_{j<N}B_j.$$
--
--   The exact arithmetic proof is independent of rationality of the real vector. Complementary coordinate cuts connect these fragments to the initial domain.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate family P9; exact real-domain coverage fragment.

import Definitions.hex_5a.hex_77.Def_RealPinwheel_FiveSixths_LinearFragment
import Definitions.hex_e5.hex_f1.Def_RealPinwheel_FiveSixths_CodeFunctionP9
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.covered_fragment_P9_0346 (d : Fin 9 → ℝ) (hΓ : ∀ a ∈ ((complementAtom (upperAtom (⟨1, by decide⟩ : Fin 9) 5 31 false)) :: (complementAtom (upperAtom (⟨7, by decide⟩ : Fin 9) 11 228 false)) :: (upperAtom (⟨5, by decide⟩ : Fin 9) 4 57 false) :: (upperAtom (⟨0, by decide⟩ : Fin 9) 11 57 false) :: (upperAtom (⟨2, by decide⟩ : Fin 9) 8 57 false) :: (complementAtom (upperAtom (⟨0, by decide⟩ : Fin 9) 5 28 false)) :: (upperAtom (⟨7, by decide⟩ : Fin 9) 3 56 false) :: (complementAtom (upperAtom (⟨7, by decide⟩ : Fin 9) 3 76 false)) :: (upperAtom (⟨2, by decide⟩ : Fin 9) 3 19 false) :: (upperAtom (⟨4, by decide⟩ : Fin 9) 1 10 true) :: (complementAtom (upperAtom (⟨3, by decide⟩ : Fin 9) 1 9 false)) :: (upperAtom (⟨5, by decide⟩ : Fin 9) 2 25 true) :: (complementAtom (upperAtom (⟨2, by decide⟩ : Fin 9) 1 8 false)) :: (complementAtom (upperAtom (⟨1, by decide⟩ : Fin 9) 4 27 true)) :: (complementAtom (upperAtom (⟨5, by decide⟩ : Fin 9) 1 18 false)) :: (complementAtom (upperAtom (⟨4, by decide⟩ : Fin 9) 1 14 false)) :: (complementAtom (upperAtom (⟨3, by decide⟩ : Fin 9) 1 13 false)) :: (complementAtom (upperAtom (⟨2, by decide⟩ : Fin 9) 13 138 false)) :: (complementAtom (upperAtom (⟨1, by decide⟩ : Fin 9) 7 68 false)) :: (upperAtom (⟨0, by decide⟩ : Fin 9) 7 34 false) :: (complementAtom (upperAtom (⟨0, by decide⟩ : Fin 9) 11 96 false)) :: initialAtoms 9 8 : List (LinearAtom 9)), a.Holds d) :
    ∃ j : Fin 7968, codeBox (codeFunctionP9 j.val) d := by sorry
