-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Ann_eR_int_088b8a522b47
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:34:35.995684+00:00
-- url     : https://prove2.me/submissions/af6c8aa2-e09b-49f3-9f18-9688e6bdeeee

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_8c.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicCharacterArchimedeanFormStatement
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_99.hex_2a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacterStatement
import Definitions.hex_5e.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdeleHaarMapEqScaledVolumeStatement
import Definitions.hex_1e.hex_7d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SchurFunctionSmoothRightInvariant
import Definitions.hex_ee.hex_a6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesSelfDual
import Definitions.hex_43.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicCharacterOrthogonalIsRational

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Ann
open GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.SelfDual Topology
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Ann
theorem _root_.solution {s : ℝ} (h : eR s = 1) : ∃ n : ℤ, s = n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨n, ?_⟩
  have h1 : (s : ℂ) = n := by
    refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
    rw [hn]
    ring
  exact_mod_cast h1
end GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Ann
