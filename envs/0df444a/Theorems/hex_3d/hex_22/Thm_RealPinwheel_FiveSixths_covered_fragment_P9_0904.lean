-- Prove2me | Theorems.hex_3d.hex_22.Thm_RealPinwheel_FiveSixths_covered_fragment_P9_0904
-- name    : RealPinwheel.FiveSixths.covered_fragment_P9_0904
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T08:58:07.371863+00:00
-- url     : https://prove2.me/theorems/3d221807-cf98-44d0-8814-ec2c81fe787a
-- title:
--   Real-domain coverage fragment P9 904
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

theorem RealPinwheel.FiveSixths.covered_fragment_P9_0904 (d : Fin 9 → ℝ) (hΓ : ∀ a ∈ ((complementAtom (upperAtom (⟨7, by decide⟩ : Fin 9) 1 62 true)) :: (upperAtom (⟨6, by decide⟩ : Fin 9) 1 31 true) :: (complementAtom (upperAtom (⟨0, by decide⟩ : Fin 9) 4 15 false)) :: (upperAtom (⟨6, by decide⟩ : Fin 9) 2 45 false) :: (upperAtom (⟨3, by decide⟩ : Fin 9) 2 15 false) :: (upperAtom (⟨5, by decide⟩ : Fin 9) 1 15 false) :: (upperAtom (⟨7, by decide⟩ : Fin 9) 1 45 false) :: (upperAtom (⟨4, by decide⟩ : Fin 9) 4 45 false) :: (complementAtom (upperAtom (⟨5, by decide⟩ : Fin 9) 3 88 false)) :: (complementAtom (upperAtom (⟨3, by decide⟩ : Fin 9) 1 10 false)) :: (complementAtom (upperAtom (⟨0, by decide⟩ : Fin 9) 5 22 false)) :: (complementAtom (upperAtom (⟨4, by decide⟩ : Fin 9) 1 16 false)) :: (upperAtom (⟨1, by decide⟩ : Fin 9) 3 16 false) :: (complementAtom (upperAtom (⟨3, by decide⟩ : Fin 9) 1 15 false)) :: (complementAtom (upperAtom (⟨2, by decide⟩ : Fin 9) 23 168 false)) :: (complementAtom (upperAtom (⟨2, by decide⟩ : Fin 9) 1 11 false)) :: (complementAtom (upperAtom (⟨1, by decide⟩ : Fin 9) 2 21 false)) :: (upperAtom (⟨0, by decide⟩ : Fin 9) 2 7 false) :: (complementAtom (upperAtom (⟨0, by decide⟩ : Fin 9) 7 34 false)) :: (complementAtom (upperAtom (⟨0, by decide⟩ : Fin 9) 11 96 false)) :: initialAtoms 9 8 : List (LinearAtom 9)), a.Holds d) :
    ∃ j : Fin 7968, codeBox (codeFunctionP9 j.val) d := by sorry
