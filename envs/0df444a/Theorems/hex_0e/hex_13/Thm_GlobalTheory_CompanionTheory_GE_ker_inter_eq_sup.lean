-- Prove2me | Theorems.hex_0e.hex_13.Thm_GlobalTheory_CompanionTheory_GE_ker_inter_eq_sup
-- name    : GlobalTheory.CompanionTheory.GE.ker_inter_eq_sup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:09:17.156669+00:00
-- url     : https://prove2.me/theorems/0e135b1c-b232-52be-a530-563a8dfc69d7
-- title:
--   GE: ker inter eq sup
-- statement:
--   The GE construction uses the ker inter eq sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedImmersionPullbackKernelSup.lean#L8-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedImmersionPullbackKernelSup.lean#L8-L33

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_85.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedImmersionPullbackKernelSup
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE

theorem GlobalTheory.CompanionTheory.GE.ker_inter_eq_sup {X Y A B Z : Scheme.{0}} (t : Y ⟶ X) (a : A ⟶ Y) (b : B ⟶ Y) (f : Z ⟶ A)
    (g : Z ⟶ B) [IsClosedImmersion t] [IsClosedImmersion a] [IsClosedImmersion b]
    (h : IsPullback f g a b) :
    Scheme.Hom.ker ((f ≫ a) ≫ t) = Scheme.Hom.ker (a ≫ t) ⊔ Scheme.Hom.ker (b ≫ t) := by sorry
