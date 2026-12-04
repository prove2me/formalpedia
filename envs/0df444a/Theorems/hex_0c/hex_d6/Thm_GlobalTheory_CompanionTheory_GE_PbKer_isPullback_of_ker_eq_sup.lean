-- Prove2me | Theorems.hex_0c.hex_d6.Thm_GlobalTheory_CompanionTheory_GE_PbKer_isPullback_of_ker_eq_sup
-- name    : GlobalTheory.CompanionTheory.GE.PbKer.isPullback_of_ker_eq_sup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:34:49.851969+00:00
-- url     : https://prove2.me/theorems/0cd64fdc-dce3-5bed-9cae-f4183971016e
-- title:
--   Pb Ker: is Pullback of ker eq sup
-- statement:
--   The Pb Ker construction uses the is Pullback of ker eq sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsPullbackOfKernelSup.lean#L8-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsPullbackOfKernelSup.lean#L8-L30

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_96.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullbackOfKernelSup
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.PbKer

theorem GlobalTheory.CompanionTheory.GE.PbKer.isPullback_of_ker_eq_sup {X A B Z : Scheme.{0}} (a : A ⟶ X) (b : B ⟶ X) (f : Z ⟶ A)
    (g : Z ⟶ B) [IsClosedImmersion a] [IsClosedImmersion b] [IsClosedImmersion (f ≫ a)]
    (h : f ≫ a = g ≫ b)
    (hk : Scheme.Hom.ker (f ≫ a) = Scheme.Hom.ker a ⊔ Scheme.Hom.ker b) :
    IsPullback f g a b := by sorry
