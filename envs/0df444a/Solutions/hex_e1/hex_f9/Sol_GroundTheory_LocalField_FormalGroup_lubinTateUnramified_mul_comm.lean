-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.lubinTateUnramified_mul_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:25:23.780736+00:00
-- url     : https://prove2.me/submissions/543741f0-712a-4b67-b8ed-48956f2a4af2

import Mathlib
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Definitions.hex_2f.hex_ee.Def_GroundTheory_LocalFields_LubinTateUnramified

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField Topology Filter
open GroundTheory GroundTheory.LocalField
open ValuativeRel
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsSepClosed Ω]
variable {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]}
variable (hf : IsLubinTateSeries π f) {n : ℕ} (hn : 0 < n) {E : IntermediateField K Ω}
  (hE : IsUnramifiedSubextension E)
variable [FiniteDimensional K E] {m : ℕ} (hEm : Module.finrank K E = m)
include hn hE
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution
    (σ τ : (lubinTateField Ω hπ hf n ⊔ E : IntermediateField K Ω) ≃ₐ[K]
      (lubinTateField Ω hπ hf n ⊔ E : IntermediateField K Ω)) :
    σ * τ = τ * σ :=
  (lubinTateUnramifiedGalEquiv hπ hf hn hE (m := Module.finrank K E) rfl).injective (by
    rw [map_mul, map_mul]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_mul, Prod.fst_mul]
      exact mul_comm (G := (𝒪[K] ⧸ Ideal.span {π ^ n})ˣ) _ _
    · rw [Prod.snd_mul, Prod.snd_mul]
      exact mul_comm (G := Multiplicative (ZMod (Module.finrank K E))) _ _)
end GroundTheory.LocalField.FormalGroup
