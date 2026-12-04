-- Prove2me | Theorems.hex_2a.hex_4d.Thm_GlobalTheory_T_exists_normal_open_subgroup_compact
-- name    : GlobalTheory.T.exists_normal_open_subgroup_compact
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:46:13.199954+00:00
-- url     : https://prove2.me/theorems/2a4da712-1a65-5c05-882d-a3bff3da51a5
-- title:
--   T: exists normal open subgroup compact
-- statement:
--   The T construction uses the exists normal open subgroup compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsNormalOpenSubgroupCompactStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsNormalOpenSubgroupCompactStatement.lean#L9-L10

import Mathlib
import Definitions.hex_70.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNormalOpenSubgroupCompact
import Mathlib
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_b7.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselianStabilizerConjugacy_LatticeUnfoldingLerayVolume
import Definitions.hex_f8.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNormalOpenSubgroupCompactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_normal_open_subgroup_compact : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (U : Set (GL (Fin n) k)), U ∈ nhds (1 : GL (Fin n) k) → ∃ K₁ : Subgroup (GL (Fin n) k), K₁ ≤ GlobalTheory.SplitWeil.KO k (Fin n) ∧ IsOpen (K₁ : Set (GL (Fin n) k)) ∧ (K₁ : Set (GL (Fin n) k)) ⊆ U ∧ K₁.relIndex (GlobalTheory.SplitWeil.KO k (Fin n)) ≠ 0 ∧ ∀ κ ∈ GlobalTheory.SplitWeil.KO k (Fin n), ∀ b ∈ K₁, κ * b * κ⁻¹ ∈ K₁ := by sorry
