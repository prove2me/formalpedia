-- Prove2me | solution 1 for GlobalTheory.Orb.IsPseudoCoeff.exists_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:27:55.062107+00:00
-- url     : https://prove2.me/submissions/2e0ef147-da5f-41b5-8a4c-8a6ee579ef5f

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_44.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableEmbeddingEquiv
import Theorems.hex_84.hex_04.Thm_GlobalTheory_Orb_IsCharFn_smul_measure
import Theorems.hex_da.hex_dc.Thm_GlobalTheory_Orb_HasOrbInt_smul_measure
import Theorems.hex_b3.hex_d1.Thm_GlobalTheory_Orb_IsPseudoCoeff_smul_measure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AdelicU GlobalTheory.OpTrace NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open scoped ENNReal NNReal Topology ComplexConjugate ContDiff InnerProductSpace Matrix
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {H n V W : Type} [Group H] [TopologicalSpace H] [Fintype n] [DecidableEq n] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [MeasurableSpace H]
  {ι : H →* Matrix n n ℂ} {μ : Measure H} {c : ℝ≥0}
variable [CompleteSpace V] [CompleteSpace W]
variable [BorelSpace H] [IsTopologicalGroup H] [SecondCountableTopology H] [LocallyCompactSpace H] [T2Space H]
  [μ.IsHaarMeasure]
namespace GlobalTheory.Orb
namespace IsPseudoCoeff
theorem _root_.solution {D : H →* (V →L[ℂ] V)} {f : H → ℂ} (h : IsPseudoCoeff ι μ D f) (ν : Measure H)
    [ν.IsHaarMeasure] : ∃ c : ℝ≥0, c ≠ 0 ∧ IsPseudoCoeff ι ν D ((c : ℂ)⁻¹ • f) := by
  have hc := (Measure.haarScalarFactor_pos_of_isHaarMeasure ν μ).ne'
  refine ⟨_, hc, ?_⟩
  have := h.smul_measure hc
  rwa [← Measure.isMulLeftInvariant_eq_smul ν μ] at this
end IsPseudoCoeff
end GlobalTheory.Orb
