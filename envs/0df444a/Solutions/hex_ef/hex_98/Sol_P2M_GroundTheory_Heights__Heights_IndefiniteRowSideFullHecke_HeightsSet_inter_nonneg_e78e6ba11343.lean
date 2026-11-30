-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_inter_nonneg_e78e6ba11343
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T06:50:03.529053+00:00
-- url     : https://prove2.me/submissions/ad70fff0-ffd2-4246-b4d1-0c60e48cec46

import Mathlib
import Definitions.hex_83.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_MemMCoordIdealIffOfIsWeightedHomogeneous
import Definitions.hex_04.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_Imports
import Definitions.hex_53.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSmoothHermConstLine
import Theorems.hex_71.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_isMultiHomog_chartMon_c8caae34c2c1
import Theorems.hex_a5.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_eval_chartMon_479f6abc4369
import Theorems.hex_47.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_ptsIntegral_nonpos_1eb88f8d4f33
import Theorems.hex_dd.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_geoNum_zero_nonneg_833afa00e713
import Theorems.hex_77.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_inter_eq_recR_ad9a574aadac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (I : Ideal (MRing ι) → (n : ℕ) → (Fin n → Geo.HermLine ι) → ℝ)
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
theorem _root_.solution (hV : CurveDivVertical.Statement) (hI : IsIntersectionFamily I)
    {W : Ideal (MRing ι)} (hW : IsArithVar W 1) {E : Geo.HermLine ι} (hE : IsSmoothHerm E)
    {d : K → ℕ} (hd : ∀ k, E.a k = d k) (c : (k : K) → ι k) (hc : chartMon c d ∉ W)
    (hle : ∀ z ∈ mcPts W, ‖∏ k, z ⟨k, c k⟩ ^ d k‖ ≤ E.h z) : 0 ≤ I W 1 ![E] := by
  rw [inter_eq_recR I hI hW hE hd (isMultiHomog_chartMon c d) hc]
  have h2 : arInt W (chartMon c d) E (Fin.elim0 : Fin 0 → Geo.HermLine ι) ≤ 0 :=
    ptsIntegral_nonpos _ _ fun z hz ↦ by
      have hpos := E.pos z hz.1
      unfold logNorm
      rw [eval_chartMon]
      exact Real.log_nonpos (div_nonneg (norm_nonneg _) hpos.le)
        ((div_le_one hpos).mpr (hle z hz))
  unfold recR
  rw [sub_nonneg]
  refine le_trans h2 (finsum_nonneg fun V ↦ finsum_nonneg fun hV' ↦ ?_)
  rw [if_neg (hV K ι W _ d hW (isMultiHomog_chartMon c d) hc V hV')]
  exact mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (Int.cast_nonneg (geoNum_zero_nonneg _ _)) (Real.log_natCast_nonneg _))
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
