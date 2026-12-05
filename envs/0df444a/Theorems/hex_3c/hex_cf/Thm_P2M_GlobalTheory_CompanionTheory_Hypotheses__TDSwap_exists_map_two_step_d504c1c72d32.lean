-- Prove2me | Theorems.hex_3c.hex_cf.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TDSwap_exists_map_two_step_d504c1c72d32
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__TDSwap_exists_map_two_step_d504c1c72d32
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:41:32.473232+00:00
-- url     : https://prove2.me/theorems/3ccfd371-0836-53d7-82b2-48ba69cb5f76
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  TDSwap exists map two step d504c1c72d32: P2 M Global Theory Companion Theory Hypotheses  TDSwap exists map two step d504c1c72d32
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  TDSwap exists map two step d504c1c72d32 construction uses the P2 M Global Theory Companion Theory Hypotheses  TDSwap exists map two step d504c1c72d32 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LanglandsDistinctCuspidalPairEmbedding.lean#L172-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LanglandsDistinctCuspidalPairEmbedding.lean#L172-L226

import Mathlib
import Definitions.hex_bc.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TotallyDisjointProductIrreducible_1cc3625b64e61d10
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_ff.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCuspidalSupportIrreducibleSmoothGL
import Definitions.hex_58.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GeometricLemmaCellOneBlockSwapEquiv
import Definitions.hex_a9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalJacquetSubquotientAtMostOneNonemptyBlock
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalPairIrreducibleProduct
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_e5.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiExteriorTensorSmoothIrreducibleIsIrreducible
import Definitions.hex_5a.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EqOfSubsingletonStep
import Definitions.hex_ce.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDistinctCuspidalPairEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.TDSwap
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.OneBlockCell GlobalTheory.JHMult GlobalTheory.Published GlobalTheory.LocGL GlobalTheory.LocGL.SupportUnique
set_option synthInstance.maxHeartbeats 400000
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__TDSwap_exists_map_two_step_d504c1c72d32 (hBZ : BernsteinZelevinskyFiniteness) {D : ℕ} (hD : 0 < D) (σ : Fin 2 → Irr k D)
    (hc : ∀ i, IsCuspidal (σ i).π) (hne : ¬ Nonempty ((σ 0).π.Equiv (σ 1).π)) {V : Type} [AddCommGroup V] [Module ℂ V]
    {μ : Representation ℂ (Levi k fun _ : Fin 2 => Fin D) V} (hμ : IsSmooth μ) (X : Subrepresentation μ)
    (a : X.toRepresentation.Equiv (piTensor fun j => (σ (Equiv.swap 0 1 j)).π))
    (q : μ.IntertwiningMap (piTensor fun i => (σ i).π)) (hqs : Function.Surjective q)
    (hq : ∀ v, q v = 0 ↔ v ∈ X.toSubmodule) :
    ∃ (φ : μ.IntertwiningMap (piTensor fun j => (σ (Equiv.swap 0 1 j)).π)) (v : V), φ v ≠ 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«TDSwap».«exists_map_two_step» := P2M_GlobalTheory_CompanionTheory_Hypotheses__TDSwap_exists_map_two_step_d504c1c72d32
