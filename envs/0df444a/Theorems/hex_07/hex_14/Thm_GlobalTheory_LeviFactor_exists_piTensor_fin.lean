-- Prove2me | Theorems.hex_07.hex_14.Thm_GlobalTheory_LeviFactor_exists_piTensor_fin
-- name    : GlobalTheory.LeviFactor.exists_piTensor_fin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:56:40.355694+00:00
-- url     : https://prove2.me/theorems/07146132-1424-5d61-87a9-95dea8e5a2cd
-- title:
--   Levi Factor: exists pi Tensor fin
-- statement:
--   The Levi Factor construction uses the exists pi Tensor fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsEquivPiExteriorTensorBlockLevi.lean#L211-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsEquivPiExteriorTensorBlockLevi.lean#L211-L269

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_e2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmRep
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpenNormalisedSubgroupSubset
import Definitions.hex_53.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContractsTensorProductChain
import Definitions.hex_96.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchurAdmissibleAlt
import Definitions.hex_0f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivExteriorTensorOfIrreducibleProdRep
import Definitions.hex_c7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveTensorLiftEquivariantMapsOfIrreducible
import Definitions.hex_5e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleSmoothQuotient
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_e6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivPiExteriorTensorBlockLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.CuspRep.LocEx Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.LeviFactor

theorem GlobalTheory.LeviFactor.exists_piTensor_fin : ∀ (n : ℕ) (Γ : Fin n → Type) [∀ j, Group (Γ j)] [∀ j, TopologicalSpace (Γ j)]
    [∀ j, IsTopologicalGroup (Γ j)],
    (∀ j, ∃ C : Subgroup (Γ j), IsOpen (C : Set (Γ j)) ∧ IsCompact (C : Set (Γ j))) →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (∀ j, Γ j) V),
    IsSmooth τ → τ.IsIrreducible → FinFixed τ →
    ∃ (s : ∀ j, IrrRep (Γ j)) (e : V ≃ₗ[ℂ] ⨂[ℂ] j, (s j).V),
      ∀ g v, e (τ g v) = piTensor (fun j => (s j).ρ) g (e v) := by sorry
