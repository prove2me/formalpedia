-- Prove2me | solution 1 for GlobalTheory.T.fractionalIdeal_basis_transport_measurePreserving
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:52:25.352185+00:00
-- url     : https://prove2.me/submissions/dbcafd88-bed8-48b7-acb2-502fef25f005

import Mathlib
import Definitions.hex_fa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FractionalIdealBasisTransportMeasurePreserving
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_44.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FractionalIdealBasisTransportMeasurePreservingStatement
import Theorems.hex_64.hex_26.Thm_GlobalTheory_SnMass_VolN_fractionalIdeal_basis_transport


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.SkewVol
open scoped TensorProduct ENNReal nonZeroDivisors Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W] (μ : Measure W) (e : mixedEmbedding.mixedSpace K ≃L[ℝ] W), MeasurePreserving e volume μ → ∀ J : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℝ W), (Submodule.span ℤ (Set.range b) : Set W) = (fun x : K => e (mixedEmbedding K x)) '' {x : K | x ∈ (J : FractionalIdeal (𝓞 K)⁰ K)} ∧ μ (ZSpan.fundamentalDomain b) = ENNReal.ofReal (FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) * (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * Real.sqrt |(discr K : ℝ)|) := by
  first | exact @GlobalTheory.SnMass.VolN.fractionalIdeal_basis_transport | exact GlobalTheory.SnMass.VolN.fractionalIdeal_basis_transport | (intros; apply GlobalTheory.SnMass.VolN.fractionalIdeal_basis_transport <;> assumption)
end _root_.GlobalTheory.T
