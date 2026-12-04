-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA.exists_torsion_point_of_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:03:20.750664+00:00
-- url     : https://prove2.me/submissions/937ad122-3249-4a2c-86b3-2a052953ef0b

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ConjugateTorsionPointExists
import Definitions.hex_c5.hex_c3.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_LambdaConjLatticeUniform
import Definitions.hex_25.hex_2a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_TwoTorsionOffKernelsExists
import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_4a.hex_4f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SigmaStarUniq
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
import Definitions.hex_c3.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ExistsTorsionPointOfLattice
import Theorems.hex_d9.hex_eb.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestA_cmTheta_eq
import Theorems.hex_6b.hex_1d.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestA_one_sub_cmTheta_eq
import Theorems.hex_48.hex_0f.Thm_Formalism_L2_Th1_F2_two_torsion_off_kernels_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical Formalism.MainNotions
open Formalism.L2.Th1 (F2.IsLat F2.HasCM)
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA
theorem _root_.solution (D : D7) (Λ : AddSubgroup ℂ) (hL : F2.IsLat Λ) : ∃ t0, GL3Theta.IsTwoTorsionPointUnkilled D Λ t0 := by
  obtain ⟨L, rfl⟩ := hL
  obtain ⟨ω₀, h0, h1, h2⟩ := Formalism.L2.Th1.F2.two_torsion_off_kernels_exists D.host.d L
  refine ⟨ω₀ / 2, ?_, ?_, ?_⟩
  · rw [show 2 * (ω₀ / 2) = ω₀ by ring]; exact h0
  · rw [← cmTheta_eq]; exact h1
  · rw [← one_sub_cmTheta_eq]; exact h2
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA
