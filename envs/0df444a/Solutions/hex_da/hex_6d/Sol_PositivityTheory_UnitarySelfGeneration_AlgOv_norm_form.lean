-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.AlgOv.norm_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:24:21.003617+00:00
-- url     : https://prove2.me/submissions/81d9bf38-62a9-4edb-9663-56a3ab9e349f

import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_b3.hex_04.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_OAlgoverAlg
import Theorems.hex_35.hex_90.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_ev_scale_of_mem
import Theorems.hex_64.hex_1a.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_multi_of_homog
import Theorems.hex_ba.hex_06.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_norm_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ)
open scoped TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.AlgOv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable {I : Type} [Fintype I] (k₀ : K) (ix : I ≃ ι k₀)
namespace PositivityTheory.UnitarySelfGeneration.AlgOv
theorem _root_.solution {y : (Σ k, ι k) → Ω} {Ωf : Type} [Field Ωf] [Algebra Ωf Ω] [Algebra.IsAlgebraic Ωf Ω]
    (yf : I → Ωf) (hyf : ∀ i, y ⟨k₀, ix i⟩ = algebraMap Ωf Ω (yf i))
    (gen : Subfield.closure (Set.range fun ij : I × I => yf ij.1 / yf ij.2) = ⊤)
    {b : MRing ι} {d : K → ℕ} (hd : IsMultiHomog b d) (hb : b ∉ mCoordIdeal y) :
    ∃ (n : ℕ) (s : MRing (fun _ : Unit => I)), IsMultiHomog s (fun _ => n) ∧
      s ∉ mCoordIdeal (ι := fun _ : Unit => I) (y ∘ blk k₀ ix) ∧
      ∀ w ∈ mcPts (mCoordIdeal y), aeval w b = 0 → aeval (w ∘ blk k₀ ix) s = 0 := by
  classical
  choose n s h1 h2 h3 h4 using norm_chart k₀ ix yf hyf gen hd hb
  refine ⟨∑ c, n c, ∏ c, s c, multi_of_homog (IsHomogeneous.prod _ _ _ fun c _ => h1 c), fun h => ?_,
    fun w hw hwb => ?_⟩
  · have := ev_scale_of_mem h fun _ => 1
    simp only [mul_one, map_prod] at this
    obtain ⟨c, -, hc⟩ := Finset.prod_eq_zero_iff.1 this
    by_cases hy : ∀ k, y ⟨k, c k⟩ ≠ 0
    · exact h2 c hy hc
    · simp [h3 c hy] at hc
  · choose c hc using hw.1
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ c) (h4 c w hw hc hwb)
end PositivityTheory.UnitarySelfGeneration.AlgOv
