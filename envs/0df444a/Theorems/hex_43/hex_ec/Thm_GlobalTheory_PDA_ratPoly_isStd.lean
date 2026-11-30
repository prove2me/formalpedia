-- Prove2me | Theorems.hex_43.hex_ec.Thm_GlobalTheory_PDA_ratPoly_isStd
-- name    : GlobalTheory.PDA.ratPoly_isStd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:55:48.859166+00:00
-- url     : https://prove2.me/theorems/43ecc442-6cca-5493-bfe6-b9520b2909ab
-- title:
--   PDA: rat Poly is Std
-- statement:
--   The PDA construction uses the rat Poly is Std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/RatBasisLinearIndependentInt.lean#L270-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/RatBasisLinearIndependentInt.lean#L270-L273

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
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
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B] {J : Ideal B}
attribute [instance] PDPoly.ring PDPoly.alg
open Polynomial TensorProduct
open Classical

theorem GlobalTheory.PDA.ratPoly_isStd : ratPoly.IsStd (dividedPowersBot ℚ) (RatAlgebra.dividedPowers (ratPoly.ext ⊥)) := by sorry
