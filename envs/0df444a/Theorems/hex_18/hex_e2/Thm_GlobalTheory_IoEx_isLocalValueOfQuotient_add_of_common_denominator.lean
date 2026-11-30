-- Prove2me | Theorems.hex_18.hex_e2.Thm_GlobalTheory_IoEx_isLocalValueOfQuotient_add_of_common_denominator
-- name    : GlobalTheory.IoEx.isLocalValueOfQuotient_add_of_common_denominator
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T17:14:58.036973+00:00
-- url     : https://prove2.me/theorems/18e284b2-703c-54d5-8b58-6e89205346a6
-- title:
--   Io Ex: is Local Value Of Quotient add of common denominator
-- statement:
--   The Io Ex construction uses the is Local Value Of Quotient add of common denominator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLocalValueOfQuotientAddOfCommonDenominator.lean#L369-L403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLocalValueOfQuotientAddOfCommonDenominator.lean#L369-L403

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesAndDerivUniqueOfCoefficients
import Definitions.hex_93.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElements
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnitStatement
import Definitions.hex_55.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveExpansionQuotientLevelOneStatement
import Definitions.hex_24.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponentsStatement
import Definitions.hex_3d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLocalValueOfQuotientAddOfCommonDenominator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.IoEx
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
variable [IsAlgClosure ℚ Ω] {X : GlobalTheory.KZ.Tower Ω ε} {A : ValuationSubring Ω} {p : ℕ} [Fact p.Prime]
  {Ωl : Type} [Field Ωl] [Algebra (O0 p) Ωl] {j : Ω →+* Ωl} {n : ℕ} {ψ : O0 p →+* Ωl} {T : GlobalTheory.K5.Tower p Ωl}

theorem GlobalTheory.IoEx.isLocalValueOfQuotient_add_of_common_denominator (hclo : IsClo p Ωl) (hreb : IsReb T n ψ) (hint : ∀ z, z ∈ A ↔ IsInt p (j z))
    (halg : ∀ z, IsAlgZp p (j z)) {y1 y2 a1 b1 a2 b2 : X.K} {κ1 κ2 : Ω} {S1 S2 : Finset Ω}
    {xa1 xb1 xa2 xb2 : Ωl} (hG1 : Good X A p n y1 a1 b1 κ1 S1) (hG2 : Good X A p n y2 a2 b2 κ2 S2)
    (ha1 : IsVal j n ψ (X.exp a1) xa1) (hb1 : IsVal j n ψ (X.exp b1) xb1)
    (ha2 : IsVal j n ψ (X.exp a2) xa2) (hb2 : IsVal j n ψ (X.exp b2) xb2)
    (hxb1 : xb1 ≠ 0) (hxb2 : xb2 ≠ 0) (hl : κ2 / κ1 ∈ A) :
    IsQ X A j n ψ (y1 + y2) (j κ1 * xa1 / xb1 + j κ2 * xa2 / xb2) := by sorry
