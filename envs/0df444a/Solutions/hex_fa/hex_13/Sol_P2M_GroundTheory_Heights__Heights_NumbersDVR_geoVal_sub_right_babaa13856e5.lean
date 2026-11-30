-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_geoVal_sub_right_babaa13856e5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:59:15.880587+00:00
-- url     : https://prove2.me/submissions/5a1d5d5b-d1e9-465f-bfd3-d71bbe825863

import Mathlib
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_6f.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsMultiHomogIdealSpanSingleton
import Definitions.hex_2f.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsCN
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_96.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSupSpanMultiHomog
import Definitions.hex_fa.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialQuotDim
import Definitions.hex_c3.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialIdealCorresp
import Definitions.hex_3e.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialIdealMultiHomog
import Definitions.hex_dc.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDimStrictDrop
import Definitions.hex_fa.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVerticalDivisorsCommute
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
import Theorems.hex_d4.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_polyVal_sub_f8bacce55cb1
import Theorems.hex_6b.hex_55.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_polyVal_fun_sub_fde591e95c3b
import Theorems.hex_fd.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_polyVal_fun_neg_c4ed5f446c92
import Theorems.hex_c2.hex_28.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HeadAdd_sub_41ce92198c50
import Theorems.hex_fa.hex_54.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_polyVal_X_mul_dd63c716e8c0
import Theorems.hex_75.hex_da.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_geoSum_sub_right_57c1318d3d85
import Theorems.hex_8e.hex_08.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_polyVal_geoSum_three_0a37ae63b7bb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
variable {K : Type*}
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution {A : List (K → ℤ) → ℤ} (hp : PermInv A) (ha : HeadAdd A) (k : ℕ)
    (a b c : K → ℤ) :
    geoVal A k a c - geoVal A k a b =
      -polyVal (fun l => A ((b - c) :: l)) ![a, b, c] (geoSum3 k (X 0) (X 1) (X 2)) := by
  have e1 : geoVal A k a c = polyVal A ![a, b, c] (geoSum k (X 0) (X 2)) :=
    (polyVal_geoSum_three A k a b c 0 2).symm
  have e2 : geoVal A k a b = polyVal A ![a, b, c] (geoSum k (X 0) (X 1)) :=
    (polyVal_geoSum_three A k a b c 0 1).symm
  rw [e1, e2, ← polyVal_sub, geoSum_sub_right, sub_mul, polyVal_sub, polyVal_X_mul hp,
    polyVal_X_mul hp, ← polyVal_fun_sub, ← polyVal_fun_neg]
  congr 1
  funext l
  show A (c :: l) - A (b :: l) = -A ((b - c) :: l)
  rw [ha.sub]
  ring
end GroundTheory.Heights₂.Heights.NumbersDVR
