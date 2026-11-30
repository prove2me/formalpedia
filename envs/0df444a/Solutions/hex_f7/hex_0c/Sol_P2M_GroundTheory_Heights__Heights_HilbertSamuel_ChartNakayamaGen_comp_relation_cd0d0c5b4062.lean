-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_comp_relation_cd0d0c5b4062
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:35:43.26717+00:00
-- url     : https://prove2.me/submissions/92a990e4-1248-4ccf-bf46-4b99b806fa45

import Mathlib
import Definitions.hex_d6.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNear
import Definitions.hex_27.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenAgree
import Definitions.hex_1e.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenLocal
import Theorems.hex_cf.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_comp_smul_mem_1060817b29c7
import Theorems.hex_a6.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_smul_sub_comp_mem_e40886bf27f3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
  {𝓜 : (K → ℤ) → Submodule S M}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
theorem _root_.solution (h𝓜 : KH.IsMGraded S ι 𝓜) {E F G : K → ℤ} {n : ℕ} {q : MRingOver S ι} {m₀ : M}
    (hm₀ : m₀ ∈ 𝓜 E) {b : Fin n → MRingOver S ι} {m₁ : Fin n → M} (hm₁ : ∀ i, m₁ i ∈ 𝓜 F)
    (h : q • m₀ = ∑ i, b i • m₁ i) :
    comp (G - E) q • m₀ = ∑ i, comp (G - F) (b i) • m₁ i := by
  have hX : comp (G - E) q • m₀ - ∑ i, comp (G - F) (b i) • m₁ i ∈ 𝓜 G := by
    refine sub_mem ?_ (Submodule.sum_mem _ fun i _ => ?_)
    · have := comp_smul_mem h𝓜 hm₀ q (g := G - E)
      rwa [add_sub_cancel] at this
    · have := comp_smul_mem h𝓜 (hm₁ i) (b i) (g := G - F)
      rwa [add_sub_cancel] at this
  have hR : comp (G - E) q • m₀ - ∑ i, comp (G - F) (b i) • m₁ i ∈ ⨆ (g) (_ : g ≠ G), 𝓜 g := by
    have e : comp (G - E) q • m₀ - ∑ i, comp (G - F) (b i) • m₁ i =
        -((q • m₀ - comp (G - E) q • m₀) - ∑ i, (b i • m₁ i - comp (G - F) (b i) • m₁ i)) := by
      rw [Finset.sum_sub_distrib, ← h]
      abel
    rw [e]
    exact neg_mem (sub_mem (smul_sub_comp_mem h𝓜 hm₀ q)
      (Submodule.sum_mem _ fun i _ => smul_sub_comp_mem h𝓜 (hm₁ i) (b i)))
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp (h𝓜.1.submodule_iSupIndep G) _ hX hR)
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
