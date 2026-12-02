-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_MetricLocal_step_07424fff2796
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:04:11.725757+00:00
-- url     : https://prove2.me/submissions/b73bf270-9fcd-4243-9dcd-0e3f2113091c

import Mathlib
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_ff.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterExtLocal
import Definitions.hex_3e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIUnique
import Definitions.hex_b2.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_MetricLocal
import Theorems.hex_c4.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_MetricLocal_le_of_mem_divSupp_5553efbb790f
import Theorems.hex_af.hex_32.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_MetricLocal_recR_congr_metric_ce99da0e2dba
import Theorems.hex_f3.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Inter_ThmIUnique_coordMonomial_not_mem_f731ea15fea9
import Theorems.hex_d6.hex_34.Thm_P2M_GroundTheory_Heights__Heights_Inter_ThmIUnique_isMultiHomog_coordMonomial_563e18c6b1cf
import Theorems.hex_55.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_divSuppArith
import Theorems.hex_ee.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_sqMetric
import Theorems.hex_c8.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_tensor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
open GroundTheory.Heights₂.Heights.ForSecondHalf.MetricLocal
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.ForSecondHalf.MetricLocal
theorem _root_.solution {I : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ} (hI : IsRFamily I)
    {P : Ideal (MRing ι)} {m : ℕ} (L L' : Fin m → HermLine ι) (A A' : HermLine ι)
    (hP : IsArithVar P (m + 1)) (hL : ∀ j, IsSmoothHerm (L j)) (hL' : ∀ j, IsSmoothHerm (L' j))
    (hA : IsSmoothHerm A) (hA' : IsSmoothHerm A') (ha : ∀ j, (L j).a = (L' j).a) (haA : A.a = A'.a)
    (hh : ∀ j, ∀ z ∈ mcPts P, (L j).h z = (L' j).h z) (hhA : ∀ z ∈ mcPts P, A.h z = A'.h z)
    (hlow : ∀ W, IsArithVar W m → P ≤ W → I W m L = I W m L') :
    I P (m + 1) (Fin.snoc L A) = I P (m + 1) (Fin.snoc L' A') := by
  classical
  have hPp : P.IsPrime := hP.2.1.1
  choose c hc using hP.2.1.2.2
  let b : K → ℕ := fun k => (-A.a k).toNat
  let e : K → ℕ := fun k => (A.a k + (b k : ℤ)).toNat
  let B : HermLine ι := HermLine.sqMetric b
  have hB : IsSmoothHerm B := isSmoothHerm_sqMetric b
  have hBa : ∀ k, B.a k = (b k : ℤ) := fun k => rfl
  let sB : MRing ι := ∏ k, (X ⟨k, c k⟩ : MRing ι) ^ b k
  let sC : MRing ι := ∏ k, (X ⟨k, c k⟩ : MRing ι) ^ e k
  have hsB : IsMultiHomog sB b := Inter.ThmIUnique.isMultiHomog_coordMonomial c b
  have hsC : IsMultiHomog sC e := Inter.ThmIUnique.isMultiHomog_coordMonomial c e
  have hsBP : sB ∉ P := Inter.ThmIUnique.coordMonomial_not_mem hPp c hc b
  have hsCP : sC ∉ P := Inter.ThmIUnique.coordMonomial_not_mem hPp c hc e
  have hCa : ∀ D : HermLine ι, D.a = A.a → ∀ k, (D.tensor B).a k = (e k : ℤ) := by
    intro D hD k
    have h0 : (0 : ℤ) ≤ A.a k + ((-A.a k).toNat : ℤ) := by
      rw [Int.toNat_eq_max]
      omega
    show D.a k + B.a k = _
    rw [hD, hBa]
    exact (Int.toNat_of_nonneg h0).symm

  have diff : ∀ (M : Fin m → HermLine ι) (D : HermLine ι), (∀ j, IsSmoothHerm (M j)) →
      IsSmoothHerm D → D.a = A.a →
      I P (m + 1) (Fin.snoc M D) = recR I P M (D.tensor B) sC - recR I P M B sB := by
    intro M D hM hD hDa
    have h1 := hI.1 P m M D B hP hM hD hB
    rw [hI.2 P m M (D.tensor B) sC e hP hM (isSmoothHerm_tensor hD hB) (hCa D hDa) hsC hsCP,
      hI.2 P m M B sB b hP hM hB hBa hsB hsBP] at h1
    linarith
  have hor : ∀ (X' : HermLine ι) (s : MRing ι), IsSectionOn P X' s →
      ∀ W ∈ divSupp P s, IsHorizontal W → I W m L = I W m L' := fun X' s hs W hW hhor =>
    hlow W ((divSuppArith K ι P m X' s W hP hs hW).1 hhor) (le_of_mem_divSupp hW)
  rw [diff L A hL hA rfl, diff L' A' hL' hA' haA.symm]
  congr 1
  · exact recR_congr_metric I P L L' _ _ sC (hor _ sC ⟨e, hCa A rfl, hsC, hsCP⟩) ha hh
      fun z hz => by show A.h z * B.h z = A'.h z * B.h z; rw [hhA z hz]
  · exact recR_congr_metric I P L L' B B sB (hor _ sB ⟨b, hBa, hsB, hsBP⟩) ha hh fun _ _ => rfl
end GroundTheory.Heights₂.Heights.ForSecondHalf.MetricLocal
