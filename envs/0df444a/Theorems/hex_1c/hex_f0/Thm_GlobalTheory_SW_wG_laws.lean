-- Prove2me | Theorems.hex_1c.hex_f0.Thm_GlobalTheory_SW_wG_laws
-- name    : GlobalTheory.SW.wG_laws
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:19:54.833711+00:00
-- url     : https://prove2.me/theorems/1cf0b095-c0c7-56d4-b4bb-cb1ec087e820
-- title:
--   SW: w G laws
-- statement:
--   The SW construction uses the w G laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/WeilActionPreservesThetaAndInnerProduct.lean#L150-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/WeilActionPreservesThetaAndInnerProduct.lean#L150-L183

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiableOnDetHMat
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PeriodsLactSymplectic
import Definitions.hex_a7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SummableNormSiegelThetaSeriesTerms
import Definitions.hex_12.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_EqOfSiegelThetaSeriesRationalEq
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_1e.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticSiegelActionMemUpperHalfSpaceAndCocyclStatement
import Definitions.hex_31.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsWeilOfSymplecticStatement
import Definitions.hex_d8.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CanonicalThetaExponentSymplecticInvariantStatement
import Definitions.hex_be.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LactMulFrame
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW
open UnAct

theorem GlobalTheory.SW.wG_laws : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ γ : GL (Fin r) E, IsUn X γ → ∀ φ : TF n g, IsSB φ → IsSB (wG X bas idx γ φ) ∧ (∀ x ∈ X.dom, thA X bas idx (wG X bas idx γ φ) (lact γ x) = thA X bas idx φ x) ∧ (∀ ψ, IsSB ψ → ip (wG X bas idx γ φ) (wG X bas idx γ ψ) = ip φ ψ ∧ wG X bas idx γ (φ + ψ) = wG X bas idx γ φ + wG X bas idx γ ψ ∧ ∀ x ∈ X.dom, thA X bas idx φ x = thA X bas idx ψ x → φ = ψ) ∧ (∀ a : ℂ, wG X bas idx γ (a • φ) = a • wG X bas idx γ φ) ∧ wG X bas idx 1 φ = φ ∧ (∀ γ', IsUn X γ' → wG X bas idx (γ' * γ) φ = wG X bas idx γ' (wG X bas idx γ φ)) ∧ ∀ y : Matrix (Fin n) (Fin r) E, wG X bas idx γ (heisG X bas y φ) = heisG X bas (y * (γ : Matrix (Fin r) (Fin r) E)ᵀ) (wG X bas idx γ φ) := by sorry
