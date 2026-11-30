-- Prove2me | Theorems.hex_20.hex_cc.Thm_GlobalTheory_AutomorphicL2KernelContinuous_kernel_locallyFinite_continuous
-- name    : GlobalTheory.AutomorphicL2KernelContinuous.kernel_locallyFinite_continuous
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:19:31.944182+00:00
-- url     : https://prove2.me/theorems/20ccfa7d-3b8b-5973-8543-9f46873e14a1
-- title:
--   Automorphic L2 Kernel Continuous: kernel locally Finite continuous
-- statement:
--   The Automorphic L2 Kernel Continuous construction uses the kernel locally Finite continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelLocallyFiniteContinuous.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelLocallyFiniteContinuous.lean#L34-L43

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_52.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLocallyFiniteContinuous
import Theorems.hex_bb.hex_63.Thm_Formalism_L2_Theta_PhiYupTied_kernel
import Theorems.hex_20.hex_9f.Thm_Formalism_ThetaLiftIndependence_orbitSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.AutomorphicL2Unitary Topology
open GlobalTheory GlobalTheory.AutomorphicL2KernelContinuous
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {Γ : Subgroup G} [DiscreteTopology Γ] {f : G → ℂ}

theorem GlobalTheory.AutomorphicL2KernelContinuous.kernel_locallyFinite_continuous :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
      (Γ : Subgroup G) [DiscreteTopology Γ] (f : G → ℂ), Continuous f → HasCompactSupport f →
      (∀ C C' : Set G, IsCompact C → IsCompact C' → {γ : Γ | ∃ x ∈ C, ∃ y ∈ C', f (x⁻¹ * γ * y) ≠ 0}.Finite) ∧
        Continuous (fun p : G × G => kernel Γ f p.1 p.2) ∧ Continuous (orbitSum Γ f) := by sorry
