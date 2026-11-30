-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.Additive.exists_norm_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:46:21.169153+00:00
-- url     : https://prove2.me/submissions/ea7d6d1d-921e-4ebe-bef5-bdf08dd001b4

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_76.hex_fb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSupported
import Definitions.hex_e2.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeakApproximationIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology NumberField.mixedEmbedding
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.Additive
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.PlaneSA.Additive
theorem _root_.solution {C : Set (InfiniteAdeleRing F)} (hC : IsCompact C) :
    ∃ R : ℝ, 0 < R ∧ ∀ c ∈ C, ∀ w : InfinitePlace F, ‖c w‖ ≤ R := by
  have h : ∀ w : InfinitePlace F, ∃ R : ℝ, ∀ c ∈ C, ‖c w‖ ≤ R := by
    intro w
    obtain ⟨R, hR⟩ := (hC.image (continuous_apply w)).isBounded.exists_norm_le
    exact ⟨R, fun c hc => hR _ ⟨c, hc, rfl⟩⟩
  choose R hR using h
  refine ⟨∑ w, |R w| + 1, by positivity, fun c hc w => ?_⟩
  calc ‖c w‖ ≤ R w := hR w c hc
    _ ≤ |R w| := le_abs_self _
    _ ≤ ∑ w, |R w| := Finset.single_le_sum (f := fun w => |R w|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w)
    _ ≤ _ := by linarith
end GlobalTheory.CompanionTheory.PlaneSA.Additive
