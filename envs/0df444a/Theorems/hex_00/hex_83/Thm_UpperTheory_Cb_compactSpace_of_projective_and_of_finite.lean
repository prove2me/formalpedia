-- Prove2me | Theorems.hex_00.hex_83.Thm_UpperTheory_Cb_compactSpace_of_projective_and_of_finite
-- name    : UpperTheory.Cb.compactSpace_of_projective_and_of_finite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:47:49.87115+00:00
-- url     : https://prove2.me/theorems/00830a44-a7b0-5fe6-accd-af94ecfac159
-- title:
--   Cb: compact Space of projective and of finite
-- statement:
--   The Cb construction uses the compact Space of projective and of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/CompactSpaceOfProjectiveAndOfFinite.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/CompactSpaceOfProjectiveAndOfFinite.lean#L39-L46

import Mathlib
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_f6.hex_75.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_CompactSpaceOfProjectiveAndOfFinite
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR KaehlerDifferential GlobalTheory.W1
attribute [local instance] MvPolynomial.gradedAlgebra

theorem UpperTheory.Cb.compactSpace_of_projective_and_of_finite :
    (∀ (Z : Scheme.{0}) (s : Z ⟶ Sp ℂ), IsProjOver s → CompactSpace Z) ∧ ∀ (Y Z : Scheme.{0}) (c : Y ⟶ Z), IsFinite c → CompactSpace Z → CompactSpace Y := by sorry
