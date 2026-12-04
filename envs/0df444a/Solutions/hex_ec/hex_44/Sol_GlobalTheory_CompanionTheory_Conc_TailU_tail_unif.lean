-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Conc.TailU.tail_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:35:51.59591+00:00
-- url     : https://prove2.me/submissions/b5e59a5f-ffd5-476c-b14c-f31570dfa385

import Mathlib
import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_d5.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UfamConst
import Definitions.hex_56.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetLIntegralLeOfBound
import Definitions.hex_9f.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_BoxVolumes_ExistsMeasureLeProd
import Definitions.hex_6f.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_SquareIntegrableCovers_SetLIntegralLeOfCover
import Definitions.hex_ae.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformBoundSiegelSet
import Theorems.hex_d7.hex_f9.Thm_GlobalTheory_CompanionTheory_Conc_TailU_tail_lib
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ENNReal
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.CompanionTheory.Conc
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Conc GlobalTheory.CompanionTheory.Conc.TailU
open GlobalTheory.CompanionTheory.SlabGlue An
namespace GlobalTheory.CompanionTheory.Conc.TailU
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [MeasurableSpace (AdelicGLn.AdelicGL K n)] [BorelSpace (AdelicGLn.AdelicGL K n)] (μ : Measure (AdelicGLn.AdelicGL K n)) [μ.IsHaarMeasure] (ι : Type)
  (f : ι → AdelicGLn.AdelicGL K n → ℂ) (κ : ℕ → ℝ), (∀ i, Continuous (f i)) → UBnd f κ → (∀ r, 0 < r → r < n → κ r < An.rho K n r) →
  ∀ ω : Set (AdelicGLn.AdelicGL K n), IsCompact ω → ω ⊆ (adelicBorel (K := K) (n := n) : Set _) → ∀ (t₀ : ℝ) (η : ℝ≥0∞), 0 < η →
  ∃ Ω : Set (AdelicGLn.AdelicGL K n), IsCompact Ω ∧ ∀ i, ∫⁻ g in An.slab ω t₀ \ Ω, ‖f i g‖ₑ ^ 2 ∂μ ≤ η := by
  intro K _ _ n m hb μ _ ι f κ hf hB hκ ω hω hωB t₀ η hη
  have e : m = measurableSpace_adelicGL := hb.measurable_eq
  subst e
  exact tail_lib K n μ ι f κ hf hB hκ ω hω hωB t₀ η hη
end GlobalTheory.CompanionTheory.Conc.TailU
