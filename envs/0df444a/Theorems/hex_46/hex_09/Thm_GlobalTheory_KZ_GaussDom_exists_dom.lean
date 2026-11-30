-- Prove2me | Theorems.hex_46.hex_09.Thm_GlobalTheory_KZ_GaussDom_exists_dom
-- name    : GlobalTheory.KZ.GaussDom.exists_dom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:51:00.143024+00:00
-- url     : https://prove2.me/theorems/460970ba-fb1c-42ed-a450-485efa29d207
-- title:
--   Gauss Dom: exists dom
-- statement:
--   The Gauss Dom construction uses the exists dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsValuationSubringGaussModularFunction.lean#L169-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsValuationSubringGaussModularFunction.lean#L169-L291

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e6.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderPfA
import Definitions.hex_30.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationSubringGaussModularFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.GaussDom
variable {Ω : Type} [Field Ω] (V : ValuationSubring Ω) {K : Type} [Field K] [Algebra Ω K]
  (e : K →ₐ[Ω] HahnSeries ℚ Ω)

theorem GlobalTheory.KZ.GaussDom.exists_dom (j : K) (hj1 : (e j).coeff (-1) = 1) (hj2 : ∀ r : ℚ, r < -1 → (e j).coeff r = 0)
    (hj3 : ∀ r, (e j).coeff r ∈ V) :
    ∃ W : ValuationSubring K, (∀ a : Ω, algebraMap Ω K a ∈ W ↔ a ∈ V) ∧
      (∀ P : Polynomial Ω, (∀ i, P.coeff i ∈ V) → (∃ i, P.coeff i ≠ 0 ∧ P.coeff i ∈ V ∧ (P.coeff i)⁻¹ ∈ V) →
        W.valuation (Polynomial.aeval j P) = 1) ∧
      ∀ f : K, (∀ r, (e f).coeff r ∈ V) → (∀ r, r ≠ 0 → (e f).coeff r ∈ V.nonunits) →
        W.valuation (f - algebraMap Ω K ((e f).coeff 0)) < 1 := by sorry
