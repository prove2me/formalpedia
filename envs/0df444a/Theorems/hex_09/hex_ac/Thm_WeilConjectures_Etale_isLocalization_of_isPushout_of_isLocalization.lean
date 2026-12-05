-- Prove2me | Theorems.hex_09.hex_ac.Thm_WeilConjectures_Etale_isLocalization_of_isPushout_of_isLocalization
-- name    : WeilConjectures.Etale.isLocalization_of_isPushout_of_isLocalization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:39.839034+00:00
-- url     : https://prove2.me/theorems/09acb515-e453-5d65-935e-6ddfaaae6a67
-- title:
--   Localization of a pushout
-- statement:
--   Let $A=S^{-1}C$, $O_1=S^{-1}C_1$, $L=S^{-1}E$ and $E_1=C_1\otimes_CE$. If $P=O_1\otimes_AL$, then $P$ is the localization of $E_1$ at the image of $S$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 12.15 (tag 00DK), p. 25. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem WeilConjectures.Etale.isLocalization_of_isPushout_of_isLocalization
    {C A C₁ O₁ E L E₁ P : Type*} [CommRing C] [CommRing A] [CommRing C₁] [CommRing O₁]
    [CommRing E] [CommRing L] [CommRing E₁] [CommRing P]
    (S : Submonoid C) [Algebra C A] [IsLocalization S A]
    [Algebra C C₁] [Algebra C O₁] [Algebra C₁ O₁] [Algebra A O₁] [IsScalarTower C C₁ O₁]
    [IsScalarTower C A O₁] [IsLocalization (Algebra.algebraMapSubmonoid C₁ S) O₁]
    [Algebra C E] [Algebra C L] [Algebra E L] [Algebra A L] [IsScalarTower C E L]
    [IsScalarTower C A L] [IsLocalization (Algebra.algebraMapSubmonoid E S) L]
    [Algebra C E₁] [Algebra C₁ E₁] [Algebra E E₁] [IsScalarTower C C₁ E₁] [IsScalarTower C E E₁]
    [Algebra.IsPushout C C₁ E E₁]
    [Algebra C P] [Algebra A P] [Algebra L P] [Algebra O₁ P] [Algebra C₁ P] [Algebra E P]
    [Algebra E₁ P]
    [IsScalarTower C E₁ P] [IsScalarTower E E₁ P] [IsScalarTower E L P] [IsScalarTower C A P]
    [IsScalarTower C L P] [IsScalarTower A L P] [IsScalarTower C C₁ P] [IsScalarTower C₁ E₁ P]
    [IsScalarTower A O₁ P] [IsScalarTower C O₁ P] [IsScalarTower C₁ O₁ P]
    [Algebra.IsPushout A L O₁ P] :
    IsLocalization (Algebra.algebraMapSubmonoid E₁ S) P := by sorry
