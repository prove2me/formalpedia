-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LFixW.psi_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:51:37.884626+00:00
-- url     : https://prove2.me/submissions/b08a2ca6-80c6-41ce-bb26-78acf5fc2dc3

import Definitions.hex_79.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWB
import Definitions.hex_c9.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LIdemEx
import Definitions.hex_82.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterConductorCondition
import Definitions.hex_6b.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixW_C
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f9.hex_a5.Thm_GlobalTheory_CompanionTheory_PsiCondLoc_exists_int_kernel
import Theorems.hex_72.hex_1b.Thm_PositivityTheory_Rg_Rsw_L_LFixW_eventually_int
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped TensorProduct
open IsDedekindDomain NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU Filter
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LFixW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [FiniteDimensional F E]
namespace PositivityTheory.Rg.Rsw.L.LFixW
theorem _root_.solution {ψ : AddChar (AF F) ℂ} (hψ : IsCharAF F ψ) :
    ∃ S₀ : Finset (HeightOneSpectrum (𝓞 F)), ∀ S, S₀ ⊆ S → ∀ y : AF F, y.1 = 0 → (∀ v ∈ S, y.2 v = 0) →
      (∀ v ∉ S, y.2 v ∈ v.adicCompletionIntegers F) → ψ y = 1 := by
  obtain ⟨α, hα, hk⟩ := GlobalTheory.CompanionTheory.PsiCondLoc.exists_int_kernel hψ
  have hα0 : (α : F) ≠ 0 := by exact_mod_cast hα
  have h1 := Filter.eventually_cofinite.1 (eventually_int (F := F) ((α : F)⁻¹))
  refine ⟨h1.toFinset, fun S hS y hy1 hyS hyI => ?_⟩
  have hu : algebraMap F (Af F) ((α : F)⁻¹) * y.2 ∈ Formalism.UG.intAd F := by
    intro v
    show (algebraMap F (Af F) ((α : F)⁻¹)) v * y.2 v ∈ v.adicCompletionIntegers F
    by_cases hv : v ∈ S
    · rw [hyS v hv, mul_zero]; exact zero_mem _
    · have hv' : v ∉ h1.toFinset := fun h => hv (hS h)
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hv'
      exact mul_mem hv' (hyI v hv)
  have e : y = pairA F 0 (algebraMap F (Af F) (α : F) * (algebraMap F (Af F) ((α : F)⁻¹) * y.2)) := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hα0, map_one, one_mul]
    exact Prod.ext hy1 rfl
  rw [e]
  exact hk _ hu
end PositivityTheory.Rg.Rsw.L.LFixW
