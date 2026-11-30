-- Prove2me | solution 1 for LevelTowerAlt.eigComp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:45:45.350443+00:00
-- url     : https://prove2.me/submissions/a050261d-c717-4848-8fd6-75b5a583aad3

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Theorems.hex_83.hex_7e.Thm_LevelTowerAlt_sum_proj
import Theorems.hex_8e.hex_66.Thm_LevelTowerAlt_proj_mem
import Theorems.hex_bf.hex_38.Thm_LevelTowerAlt_proj_eig_self
import Theorems.hex_12.hex_04.Thm_LevelTowerAlt_proj_eig_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E]
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable (ρ : 𝓞 E →+* Module.End ℂ W)
variable {ρ}
variable (ρ)
namespace LevelTowerAlt
theorem _root_.solution (s : 𝓞 E →+* ℂ) (x : W) : eigComp ρ s x = proj ρ s x := by
  classical
  have hsup : (⨆ σ' ∈ {σ' : 𝓞 E →+* ℂ | σ' ≠ s}, eigSp ρ σ') ≤ LinearMap.ker (proj ρ s) := by
    refine iSup₂_le fun t ht => ?_
    intro y hy
    exact LinearMap.mem_ker.mpr (proj_eig_ne hy (Ne.symm ht))
  have hex : ∃ p ∈ eigSp ρ s, x - p ∈ ⨆ σ' ∈ {σ' : 𝓞 E →+* ℂ | σ' ≠ s}, eigSp ρ σ' := by
    refine ⟨proj ρ s x, proj_mem ρ s x, ?_⟩
    have h1 := sum_proj ρ x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)] at h1
    rw [sub_eq_iff_eq_add'.mpr h1.symm]
    refine Submodule.sum_mem _ fun t ht => ?_
    have hts : t ≠ s := Finset.ne_of_mem_erase ht
    exact Submodule.mem_iSup_of_mem t (Submodule.mem_iSup_of_mem hts (proj_mem ρ t x))
  unfold eigComp
  rw [dif_pos hex]
  have h2 := hsup hex.choose_spec.2
  rw [LinearMap.mem_ker, map_sub, proj_eig_self hex.choose_spec.1, sub_eq_zero] at h2
  exact h2.symm
end LevelTowerAlt
