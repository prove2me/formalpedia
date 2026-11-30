-- Prove2me | Theorems.hex_11.hex_1e.Thm_GlobalTheory_ValuationCompositionDivisor_valR_comp
-- name    : GlobalTheory.ValuationCompositionDivisor.valR_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:14:20.026357+00:00
-- url     : https://prove2.me/theorems/111e1673-6eec-54c7-9116-a77091a57a45
-- title:
--   Valuation Composition Divisor: val R comp
-- statement:
--   The Valuation Composition Divisor construction uses the val R comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValRComp.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValRComp.lean#L8-L12

import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_04.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValRComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ValuationCompositionDivisor

theorem GlobalTheory.ValuationCompositionDivisor.valR_comp {A : Type} [CommRing A] {X Y : Scheme.{0}} (p : Sp A ⟶ X) (ψ : X ⟶ Y)
    (U : Y.Opens) (f : Γ(Y, U)) :
    valR (p ≫ ψ) U f = valR p (ψ ⁻¹ᵁ U) ((ψ.app U).hom f) := by sorry
