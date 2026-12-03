-- Prove2me | solution 1 for P2M_CoverDenseAlt_Rename__recR_map_c3510e77ff67
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:35:38.889308+00:00
-- url     : https://prove2.me/submissions/0266efb3-eba8-4647-8959-316a1bcdcd01

import Definitions.hex_52.hex_a5.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_HeightRecRFull
import Definitions.hex_a8.hex_2a.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_PtsIntegralMap
import Theorems.hex_c1.hex_29.Thm_P2M_CoverDenseAlt_Rename__comap_C_c3bfde6a67f4
import Theorems.hex_47.hex_fa.Thm_P2M_CoverDenseAlt_Rename__sup_map_459082e4b8d5
import Theorems.hex_f1.hex_4b.Thm_P2M_CoverDenseAlt_Rename__divSupp_map_5fa651071070
import Theorems.hex_7e.hex_9a.Thm_P2M_CoverDenseAlt_Rename__multAt_map_cc0d999f0241
import Theorems.hex_d4.hex_4b.Thm_P2M_CoverDenseAlt_Rename__geoNum_map_6152d9f3aea9
import Theorems.hex_b6.hex_01.Thm_P2M_CoverDenseAlt_Rename__ptsIntegral_map_b0b604a893c4
import Theorems.hex_96.hex_89.Thm_P2M_GroundTheory_Heights__Heights_map_ringEquiv_injective_a552ea8108be


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CoverDenseAlt CoverDenseAlt.Rename₂
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights
variable {K : Type} [Fintype K] {ι ι' : K → Type} [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]
  (e : ∀ k, ι k ≃ ι' k)
namespace CoverDenseAlt.Rename₂
theorem _root_.solution [Nonempty K] (I : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ)
    (I' : Ideal (MRing ι') → (n : ℕ) → (Fin n → HermLine ι') → ℝ)
    (W : Ideal (MRing ι)) (hW : IsMultiHomogIdeal W) (hfin : Finite (projPts W))
    (A : HermLine ι) (A' : HermLine ι') (s : MRing ι)
    (hinv : ∀ (c : K → ℂ) (z : (Σ k, ι' k) → ℂ), (∀ k, c k ≠ 0) → z ∈ mcPts (W.map (ren e)) →
      logNorm A' (ren e s) (fun p => c p.1 * z p) = logNorm A' (ren e s) z)
    (hA : ∀ z, (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → A'.h z = A.h (pull e z))
    (hvert : ∀ V ∈ divSupp (W.map (ren e)) (ren e s), ¬ IsHorizontal V)
    (hc : ∀ V ∈ divSupp (W.map (ren e)) (ren e s), ∀ c c' : ∀ k, ι' k, (∀ k, (X ⟨k, c k⟩ : MRing ι') ∉ V) →
      (∀ k, (X ⟨k, c' k⟩ : MRing ι') ∉ V) → Nonempty ((MRing ι' ⧸ chartId V c) ≃+* (MRing ι' ⧸ chartId V c'))) :
    recR I' (W.map (ren e)) (Fin.elim0 : Fin 0 → HermLine ι') A' (ren e s) =
      recR I W (Fin.elim0 : Fin 0 → HermLine ι) A s := by
  unfold recR
  congr 1
  · rw [divSupp_map] at hvert hc ⊢
    rw [finsum_mem_image (map_ringEquiv_injective (ren e)).injOn]
    refine finsum_mem_congr rfl fun V hV => ?_
    have h1 := hvert _ ⟨V, hV, rfl⟩
    have h2 : ¬ IsHorizontal V := by
      intro h
      apply h1
      unfold IsHorizontal
      rw [comap_C]
      exact h
    have h3 : charOf (V.map (ren e)) = charOf V := by simp only [charOf, comap_C]
    rw [if_neg h1, if_neg h2, sup_map, multAt_map, h3, geoNum_map e V hV.2 _ _ (hc _ ⟨V, hV, rfl⟩)]
  · have e0 : (fun j z => Real.log (((Fin.elim0 : Fin 0 → HermLine ι) j).h z)) =
        (Fin.elim0 : Fin 0 → ((Σ k, ι k) → ℂ) → ℝ) := funext fun j => j.elim0
    have e1 : (fun j z => Real.log (((Fin.elim0 : Fin 0 → HermLine ι') j).h z)) =
        (Fin.elim0 : Fin 0 → ((Σ k, ι' k) → ℂ) → ℝ) := funext fun j => j.elim0
    rw [arInt, arInt, e0, e1]
    refine ptsIntegral_map e W hW hfin _ _ hinv fun z hz => ?_
    rw [logNorm, logNorm, eval_ren, hA z hz.1]
end CoverDenseAlt.Rename₂
