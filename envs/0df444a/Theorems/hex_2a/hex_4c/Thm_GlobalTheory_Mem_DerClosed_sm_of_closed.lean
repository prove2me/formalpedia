-- Prove2me | Theorems.hex_2a.hex_4c.Thm_GlobalTheory_Mem_DerClosed_sm_of_closed
-- name    : GlobalTheory.Mem.DerClosed.sm_of_closed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:05:19.442208+00:00
-- url     : https://prove2.me/theorems/2a4ca22a-8c20-5192-a260-f99442caa61b
-- title:
--   Der Closed: sm of closed
-- statement:
--   The Der Closed construction uses the sm of closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemSmoothFunctionsOfClosedRightDerivatives.lean#L146-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemSmoothFunctionsOfClosedRightDerivatives.lean#L146-L205

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKind
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DerClosed
open GlobalTheory.SmoothForms GlobalTheory.SmoothForms.SecondKind NormedSpace Filter Asymptotics
open scoped ContDiff Topology
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {𝔸 L G : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup L]
  [NormedSpace ℝ L] [Group G] {σ : 𝔸 →ₗ[ℝ] 𝔸} {j : L →ₗ[ℝ] 𝔸} {s : 𝔸 → G}

theorem GlobalTheory.Mem.DerClosed.sm_of_closed (H : IsLieData σ j s) (hl : HasLog σ j) (T : Set L) (hT : Submodule.span ℝ T = ⊤)
    (𝒮 : Set (G → ℂ)) (hc : ∀ φ ∈ 𝒮, ∀ g, ContinuousOn (fun u => φ (g * s u)) {u | σ u * u = 1})
    (hd : ∀ φ ∈ 𝒮, ∀ X ∈ T, ∃ φ' ∈ 𝒮, ∀ g, HasDerivAt (fun t : ℝ => φ (g * expMap j s (t • X))) (φ' g) 0) :
    ∀ φ ∈ 𝒮, Sm (expMap j s) φ := by sorry
