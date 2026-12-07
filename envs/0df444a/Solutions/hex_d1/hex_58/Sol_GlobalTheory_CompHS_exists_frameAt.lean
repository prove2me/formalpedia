-- Prove2me | solution 1 for GlobalTheory.CompHS.exists_frameAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:18:52.529313+00:00
-- url     : https://prove2.me/submissions/fe0ea182-1e53-4bcd-92dd-ebd44f7cde33

import Mathlib
import Definitions.hex_ce.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolMeasureOfAdd
import Definitions.hex_f5.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomWeightHomWeight
import Theorems.hex_16.hex_21.Thm_GlobalTheory_CompHS_exists_frameAt_of_eq
import Theorems.hex_3b.hex_45.Thm_GlobalTheory_CompHS_mem_flagIdx
import Theorems.hex_f5.hex_11.Thm_GlobalTheory_CompHS_exists_flagPt_eq
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CxPts
open GlobalTheory.AllWt (secZ exOf wtOf lieFacZ modelWt homN)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag kap)
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {Y : Model Xo c (RingHom.id c.F)} {r : ℕ}
variable {X : FlagCover Y} {Z : Comp Xo c} (M : Modif (str₀ X Z) (U₀ X Z) (dimFlag Dw))
  (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (x : ℝ)
variable {U} {σ : c.F →+* ℂ} {la a b : AllWt.Weight Dw}
variable {M x} {y : CxPts M.str σ}
namespace GlobalTheory.CompHS
theorem _root_.solution (hU : IsUnf (U (goodOf c σ))) (hy : y ∈ ptsIn M.str σ M.off) {j : X.F.J}
    (hj : y ∈ ptsIn M.str σ ((Lmod M la).U (flagIdx M la j))) :
    ∃ k w t, FrameAt X (U (goodOf c σ)) (flagPt M y) j k w t :=
  let ⟨k, w, h⟩ := exists_flagPt_eq hU hy
  ⟨k, w, exists_frameAt_of_eq h (mem_flagIdx.1 (goodPt_mem hj))⟩
end GlobalTheory.CompHS
