-- Prove2me | Theorems.hex_07.hex_4a.Thm_GlobalTheory_WeakTop_compact_of_basis
-- name    : GlobalTheory.WeakTop.compact_of_basis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:19:34.647137+00:00
-- url     : https://prove2.me/theorems/074a4256-cd42-5c35-b67a-32fd0e6d280c
-- title:
--   Weak Top: compact of basis
-- statement:
--   The Weak Top construction uses the compact of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWeakTopologyWittTiltTensor.lean#L272-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWeakTopologyWittTiltTensor.lean#L272-L294

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology TensorProduct
open GlobalTheory GlobalTheory.WeakTop

theorem GlobalTheory.WeakTop.compact_of_basis {p : ℕ} [Fact p.Prime] {T ι : Type} [AddCommGroup T] [Module ℤ_[p] T]
    [TopologicalSpace T] [ContinuousAdd T] [Fintype ι] (b : Module.Basis ι ℤ_[p] T)
    (h : ∀ t : T, Continuous fun c : ℤ_[p] => c • t) :
    CompactSpace T ∧ ∀ U ∈ 𝓝 (0 : T), ∃ k : ℕ, ∀ t : T, p ^ k • t ∈ U := by sorry
