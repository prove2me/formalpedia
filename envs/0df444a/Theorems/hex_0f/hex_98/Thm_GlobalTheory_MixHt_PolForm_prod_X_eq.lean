-- Prove2me | Theorems.hex_0f.hex_98.Thm_GlobalTheory_MixHt_PolForm_prod_X_eq
-- name    : GlobalTheory.MixHt.PolForm.prod_X_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:50:17.608474+00:00
-- url     : https://prove2.me/theorems/0f98d7e7-dc2e-5e12-9f3a-312f8340410b
-- title:
--   Pol Form: prod X eq
-- statement:
--   The Pol Form construction uses the prod X eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearFunctionalOfSymmetricMultiadditive.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearFunctionalOfSymmetricMultiadditive.lean#L17-L19

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_5b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearFunctionalOfSymmetricMultiadditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
open GlobalTheory GlobalTheory.MixHt GlobalTheory.MixHt.PolForm

theorem GlobalTheory.MixHt.PolForm.prod_X_eq {ι : Type} {n : ℕ} (c : Fin n → ι) :
    (∏ a, X (c a) : MvPolynomial ι ℝ) = monomial (expv c) 1 := by sorry
