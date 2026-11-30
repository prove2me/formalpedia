-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.Adapted.iSup_eigSp_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:48:07.689859+00:00
-- url     : https://prove2.me/submissions/2f7081e8-097e-4ff5-8868-97238efe87a7

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_c9.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramDetNeZeroOfIndep
import Definitions.hex_dd.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdaptedGramDetPositive
import Theorems.hex_a7.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Adapted_eigSp_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Adapted
variable {k V O : Type} [Field k] [AddCommGroup V] [Module k V] [CommRing O]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Adapted
theorem _root_.solution (ρ : O →+* Module.End k V) (T : Set (O →+* k)) (a : O) {x : V}
    (hx : x ∈ ⨆ τ ∈ T, eigSp ρ τ) : ρ a x ∈ ⨆ τ ∈ T, eigSp ρ τ := by
  have hle : (⨆ τ ∈ T, eigSp ρ τ) ≤ (⨆ τ ∈ T, eigSp ρ τ).comap (ρ a) := by
    refine iSup₂_le fun τ hτ y hy => ?_
    rw [Submodule.mem_comap, eigSp_apply hy a]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem τ (Submodule.mem_iSup_of_mem hτ hy))
  exact hle hx
end GlobalTheory.CompanionTheory.Ar.Cusp.Adapted
