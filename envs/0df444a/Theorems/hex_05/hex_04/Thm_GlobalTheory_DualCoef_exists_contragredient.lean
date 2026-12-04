-- Prove2me | Theorems.hex_05.hex_04.Thm_GlobalTheory_DualCoef_exists_contragredient
-- name    : GlobalTheory.DualCoef.exists_contragredient
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:49:01.84431+00:00
-- url     : https://prove2.me/theorems/0504c6e1-5b51-5c6e-839d-ef8e28cd372b
-- title:
--   Dual Coef: exists contragredient
-- statement:
--   The Dual Coef construction uses the exists contragredient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCoefficientSpaceDualDiscreteSeriesModelPos.lean#L15-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCoefficientSpaceDualDiscreteSeriesModelPos.lean#L15-L110

import Mathlib
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
import Definitions.hex_9d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteSmoothIrreducible
import Definitions.hex_c7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorProductDefiniteUnitaryLocalModelsIrreducib
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_3f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCoefficientSpaceDualDiscreteSeriesModelPos
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.DualCoef

theorem GlobalTheory.DualCoef.exists_contragredient {G X κ : Type} [Group G] [TopologicalSpace G] [AddCommGroup X] [Module ℂ X] [Fintype κ]
    (B : Module.Basis κ ℂ X) (T : G →* Module.End ℂ X)
    (hu : ∀ g p q, B.repr (T g⁻¹ (B p)) q = starRingEnd ℂ (B.repr (T g (B q)) p))
    (hc : ∀ p q, Continuous fun g => B.repr (T g (B q)) p)
    (hi : ∀ U : Submodule ℂ X, (∀ g, ∀ x ∈ U, T g x ∈ U) → U = ⊥ ∨ U = ⊤) :
    ∃ (ρ : G →* Module.End ℂ (EuclideanSpace ℂ κ)) (e : EuclideanSpace ℂ κ ≃ₗ[ℂ] Module.Dual ℂ X),
      (∀ g w x, e (ρ g w) x = e w (T g⁻¹ x)) ∧ (∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) ∧
      (∀ x, Continuous fun g => ρ g x) ∧
      ∀ U : Submodule ℂ (EuclideanSpace ℂ κ), (∀ g, U.map (ρ g) ≤ U) → U = ⊥ ∨ U = ⊤ := by sorry
