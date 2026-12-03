-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_geoVal_cocycle_6cb8c9ec31de
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T04:50:21.623809+00:00
-- url     : https://prove2.me/submissions/f5032159-d9b2-4a67-a9a6-3bf8634facf2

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
import Theorems.hex_fa.hex_13.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_geoVal_sub_right_babaa13856e5
import Theorems.hex_ab.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_geoVal_sub_left_5612006c28ae
import Theorems.hex_cc.hex_99.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_add_cycle_01a059832c21
import Theorems.hex_af.hex_28.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_fun_sub_378dfe93f818
import Theorems.hex_b2.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_fun_add_93af8df5d9c6
import Theorems.hex_e6.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_congr_d6ff60ea37b8
import Theorems.hex_8d.hex_18.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_polyVal_f4007d697fa2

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
variable {K : Type*} {ι : K → Type*} {R : Type*} [CommRing R]
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution {A : Ideal (MRing ι R) → List (K → ℤ) → ℤ}
    {Z Z' : Ideal (MRing ι R) → ℤ} (hZ : (Function.support Z).Finite)
    (hZ' : (Function.support Z').Finite) (hp : ∀ W, PermInv (A W))
    (ha : ∀ W, Z W ≠ 0 → HeadAdd (A W)) (ha' : ∀ W, Z' W ≠ 0 → HeadAdd (A W)) (k : ℕ)
    (a b c : K → ℤ)
    (hC : ∀ l, cycEval (fun W => A W ((b - c) :: l)) Z = cycEval (fun W => A W ((a - b) :: l)) Z') :
    cycEval (fun W => geoVal (A W) k a c) (Z + Z') =
      cycEval (fun W => geoVal (A W) k a b) Z + cycEval (fun W => geoVal (A W) k b c) Z' := by
  have e1 : cycEval (fun W => geoVal (A W) k a c) Z = cycEval (fun W => geoVal (A W) k a b -
      polyVal (fun l => A W ((b - c) :: l)) ![a, b, c] (geoSum3 k (X 0) (X 1) (X 2))) Z :=
    cycEval_congr fun W hW => by
      have := geoVal_sub_right (hp W) (ha W hW) k a b c
      linarith
  have e2 : cycEval (fun W => geoVal (A W) k a c) Z' = cycEval (fun W => geoVal (A W) k b c +
      polyVal (fun l => A W ((a - b) :: l)) ![a, b, c] (geoSum3 k (X 0) (X 1) (X 2))) Z' :=
    cycEval_congr fun W hW => by
      have := geoVal_sub_left (hp W) (ha' W hW) k a b c
      linarith
  have e3 : cycEval (fun W => polyVal (fun l => A W ((b - c) :: l)) ![a, b, c]
        (geoSum3 k (X 0) (X 1) (X 2))) Z =
      cycEval (fun W => polyVal (fun l => A W ((a - b) :: l)) ![a, b, c]
        (geoSum3 k (X 0) (X 1) (X 2))) Z' := by
    rw [cycEval_polyVal hZ (fun W l => A W ((b - c) :: l)),
      cycEval_polyVal hZ' (fun W l => A W ((a - b) :: l))]
    congr 1
    funext l
    exact hC l
  rw [cycEval_add_cycle hZ hZ', e1, e2, cycEval_fun_sub hZ, cycEval_fun_add hZ', e3]
  ring
end GroundTheory.Heights₂.Heights.NumbersDVR
