-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Shuffle2.injective_of_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:34:12.573832+00:00
-- url     : https://prove2.me/submissions/f16b53a8-afaa-4d50-a7a7-0851a67b4eaa

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_ed.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityCuspidalProductStatement
import Definitions.hex_18.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySubquotientLe
import Definitions.hex_43.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SocleOfMultiplicityOne
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_a9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientOfEquiv
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_8f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeCuspidalPairLength
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_44.hex_78.Thm_GlobalTheory_LeviFactor_FinFixed_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Shuffle2
variable {G G' V W : Type} [Group G] [Group G'] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.Shuffle2
theorem _root_.solution (ψ : G' →* G) (hψ : Function.Surjective ψ) {ρ : Representation ℂ G V}
    (hρ : ρ.IsIrreducible) {σ : Representation ℂ G' W}
    (f : Representation.IntertwiningMap (ρ.comp ψ : Representation ℂ G' V) σ) {v : V} (hv : f v ≠ 0) : Function.Injective f := by
  have hK : ∀ (g : G) (w : V), w ∈ LinearMap.ker f.toLinearMap → ρ g w ∈ LinearMap.ker f.toLinearMap := by
    intro g w hw
    obtain ⟨g', rfl⟩ := hψ g
    have h1 := Representation.IntertwiningMap.isIntertwining _ _ f g' w
    rw [LinearMap.mem_ker] at hw ⊢
    have h2 : f w = 0 := hw
    rw [h2, map_zero] at h1
    exact h1
  have hs : IsSimpleOrder (Subrepresentation ρ) := hρ
  rcases hs.eq_bot_or_eq_top ⟨LinearMap.ker f.toLinearMap, fun g w hw => hK g w hw⟩ with h | h
  · have h2 := congrArg Subrepresentation.toSubmodule h
    exact LinearMap.ker_eq_bot.mp h2
  · exfalso
    have h2 := congrArg Subrepresentation.toSubmodule h
    have h3 : LinearMap.ker f.toLinearMap = (⊤ : Subrepresentation ρ).toSubmodule := h2
    have hv' : v ∈ LinearMap.ker f.toLinearMap := by
      rw [h3]
      exact Submodule.mem_top
    exact hv hv'
end GlobalTheory.CompanionTheory.Shuffle2
