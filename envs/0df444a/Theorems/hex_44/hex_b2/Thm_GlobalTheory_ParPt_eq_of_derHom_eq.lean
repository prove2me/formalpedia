-- Prove2me | Theorems.hex_44.hex_b2.Thm_GlobalTheory_ParPt_eq_of_derHom_eq
-- name    : GlobalTheory.ParPt.eq_of_derHom_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:32:10.255613+00:00
-- url     : https://prove2.me/theorems/44b218d3-42f6-58b1-9b95-ee5ed9865ac0
-- title:
--   Par Pt: eq of der Hom eq
-- statement:
--   The Par Pt construction uses the eq of der Hom eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfDerHomEq.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfDerHomEq.lean#L33-L36

import Mathlib
import Definitions.hex_67.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SurjectiveOfIsPullbackSqZero
import Definitions.hex_f5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCrystallineFormLiftDifferenceEqSum
import Definitions.hex_a2.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfDerHomEq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory AlgebraicGeometry KaehlerDifferential
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR
open GlobalTheory GlobalTheory.ParPt
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

theorem GlobalTheory.ParPt.eq_of_derHom_eq {δ₁ δ₂ : Ω[B⁄R] →ₗ[B] B} (h : ∀ b, derHom δ₁ b = derHom δ₂ b) : δ₁ = δ₂ := by sorry
