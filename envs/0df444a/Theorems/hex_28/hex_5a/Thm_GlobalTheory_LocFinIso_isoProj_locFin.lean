-- Prove2me | Theorems.hex_28.hex_5a.Thm_GlobalTheory_LocFinIso_isoProj_locFin
-- name    : GlobalTheory.LocFinIso.isoProj_locFin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:47:45.979578+00:00
-- url     : https://prove2.me/theorems/285aaccb-b4f0-46e4-b105-6b6151c309be
-- title:
--   Loc Fin Iso: iso Proj loc Fin
-- statement:
--   The Loc Fin Iso construction uses the iso Proj loc Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KFiniteVectorsFiniteMatrixCoeff.lean#L16-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KFiniteVectorsFiniteMatrixCoeff.lean#L16-L124

import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
import Definitions.hex_f1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemisimpleEquivariantProjectionStatement
import Definitions.hex_02.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemisimpleAnnihilatorSpanEndomorphismsStatement
import Definitions.hex_f8.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeVectorMatrixCoefficientsStatement
import Definitions.hex_b9.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftMulUnitaryRepresentationStatement
import Definitions.hex_ff.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCocycleRepresentationStatement
import Definitions.hex_94.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMatrixCoefficientsStatement
import Definitions.hex_fb.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeSubrepresentationExistsStatement
import Definitions.hex_3b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemisimpleEquivariantProjectionUniqueStatement
import Definitions.hex_c9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFiniteVectorsFiniteMatrixCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
open GlobalTheory GlobalTheory.LocFinIso

theorem GlobalTheory.LocFinIso.isoProj_locFin : ∀ (G : Type) [Group G] [TopologicalSpace G] (K : Set G) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : G →* Module.End ℂ V) (D : Submodule ℂ V), (1 : G) ∈ K → (∀ k ∈ K, ∀ k' ∈ K, k * k' ∈ K) → (∀ k ∈ K, k⁻¹ ∈ K) → (∀ k ∈ K, ∀ x ∈ D, ρ k x ∈ D) → (∀ x ∈ D, ∃ (m : ℕ) (b : Fin m → V) (A : G → Matrix (Fin m) (Fin m) ℂ), LinearIndependent ℂ b ∧ (∀ i, b i ∈ D) ∧ x ∈ Submodule.span ℂ (Set.range b) ∧ (∀ k ∈ K, ∀ j, ρ k (b j) = ∑ i, A k i j • b i) ∧ (∀ k ∈ K, A k ∈ Matrix.unitaryGroup (Fin m) ℂ) ∧ ContinuousOn A K) → ∀ Φ : ↥D, ∃ (m : ℕ) (τ : G → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))), (τ 1 = 1 ∧ (∀ k ∈ K, ∀ k' ∈ K, τ (k * k') = τ k * τ k') ∧ (∀ k ∈ K, ∀ v, ‖τ k v‖ = ‖v‖) ∧ ∀ v, ContinuousOn (fun k => τ k v) K) ∧ ∃ P : ↥D →ₗ[ℂ] ↥D, P Φ = Φ ∧ (∀ x, P (P x) = P x) ∧ (∀ x y : ↥D, ∃ (n : ℕ) (c : Fin n → ℂ) (k : Fin n → G), (∀ i, k i ∈ K) ∧ ((P x : ↥D) : V) = ∑ i, c i • ρ (k i) (x : V) ∧ ((P y : ↥D) : V) = ∑ i, c i • ρ (k i) (y : V) ∧ ((P y : ↥D) : V) = ∑ i, starRingEnd ℂ (c i) • ρ (k i)⁻¹ (y : V)) ∧ ∀ x : ↥D, ∃ T : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] V, (∀ k ∈ K, ∀ v, T (τ k v) = ρ k (T v)) ∧ ((P x : ↥D) : V) ∈ LinearMap.range T := by sorry
