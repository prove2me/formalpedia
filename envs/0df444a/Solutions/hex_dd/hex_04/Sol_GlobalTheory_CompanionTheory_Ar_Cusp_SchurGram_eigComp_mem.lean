-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.SchurGram.eigComp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:56:53.627103+00:00
-- url     : https://prove2.me/submissions/7ddc6d24-0c62-45ba-a48b-21f4fd022c83

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_1b.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_QuotientFamilyEigenFrame
import Theorems.hex_87.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SchurGram_mem_eigSp_iff
import Theorems.hex_dd.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SchurGram_exists_proj
import Theorems.hex_f1.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SchurGram_exists_eigLin
import Theorems.hex_ea.hex_dd.Thm_GlobalTheory_CompanionTheory_Relay_riemann_lattice_eigen_projection
import Theorems.hex_9b.hex_07.Thm_GlobalTheory_T_riemann_lattice_eigen_projection


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.SchurGram
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
  GroundTheory.Heights₂.Heights.Regular
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  (R : RiemLat E g Λ)
namespace GlobalTheory.CompanionTheory.Ar.Cusp.SchurGram
theorem _root_.solution (W : Submodule ℂ (Fin g → ℂ)) (hW : ∀ a, ∀ y ∈ W, R.B a y ∈ W) (s : 𝓞 E →+* ℂ)
    {y : Fin g → ℂ} (hy : y ∈ W) : eigComp R.B s y ∈ W := by
  classical
  obtain ⟨-, -, h1, h2, -⟩ := GlobalTheory.T.riemann_lattice_eigen_projection E g Λ Unit R
  obtain ⟨Ls, hLs⟩ := exists_eigLin R s
  obtain ⟨L, hLW, hLid, hLF⟩ := exists_proj R.B W hW s
    ((Finset.univ.image fun t : E →+* ℂ => t.comp (algebraMap (𝓞 E) E)).erase s) (Finset.notMem_erase _ _)
  have key : ∀ t : E →+* ℂ, ∀ x ∈ eigSp R.B (t.comp (algebraMap (𝓞 E) E)), L x = Ls x := by
    intro t x hx
    by_cases ht : t.comp (algebraMap (𝓞 E) E) = s
    · rw [ht] at hx
      rw [hLid x hx, hLs, (h1 s).2.1 x hx]
    · rw [hLF _ (Finset.mem_erase.2 ⟨ht, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩) x hx]
      obtain ⟨a, ha⟩ : ∃ a, (t.comp (algebraMap (𝓞 E) E)) a ≠ s a := by
        by_contra h
        push Not at h
        exact ht (RingHom.ext h)
      have e1 := (h1 s).2.2.2 a x
      rw [(mem_eigSp_iff _ _ _).1 hx a, ← hLs, ← hLs, map_smul] at e1
      have e2 : ((t.comp (algebraMap (𝓞 E) E)) a - s a) • Ls x = 0 := by rw [sub_smul, e1, sub_self]
      exact ((smul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 ha)).symm
  have e : L y = Ls y := by
    calc L y = L (∑ t : E →+* ℂ, eigComp R.B (t.comp (algebraMap (𝓞 E) E)) y) := by rw [h2 y]
      _ = Ls (∑ t : E →+* ℂ, eigComp R.B (t.comp (algebraMap (𝓞 E) E)) y) := by
        rw [map_sum, map_sum]
        exact Finset.sum_congr rfl fun t _ => key t _ ((h1 _).1 y)
      _ = Ls y := by rw [h2 y]
  rw [← hLs, ← e]
  exact hLW y hy
end GlobalTheory.CompanionTheory.Ar.Cusp.SchurGram
