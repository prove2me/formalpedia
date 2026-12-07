-- Prove2me | Theorems.hex_33.hex_52.Thm_P2M_GlobalTheory_CompHS_homWeight___59fcca3811df
-- name    : P2M_GlobalTheory_CompHS_homWeight___59fcca3811df
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:19:06.872196+00:00
-- url     : https://prove2.me/theorems/33529b6f-6179-5af1-beb1-0ef42b98ab75
-- title:
--   P2 M Global Theory Comp HS hom Weight   59fcca3811df: P2 M Global Theory Comp HS hom Weight   59fcca3811df
-- statement:
--   The P2 M Global Theory Comp HS hom Weight   59fcca3811df construction uses the P2 M Global Theory Comp HS hom Weight   59fcca3811df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsHomWeightHomWeight.lean#L83-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsHomWeightHomWeight.lean#L83-L87

import Mathlib
import Definitions.hex_ce.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolMeasureOfAdd
import Definitions.hex_f5.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomWeightHomWeight
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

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

theorem P2M_GlobalTheory_CompHS_homWeight___59fcca3811df (la : AllWt.Weight Dw) {σ : c.F →+* ℂ} (j : X.F.J) (y : CxPts M.str σ)
    (z : CxPts (flagStr X) (goodOf c σ)) (hz : z.1 = flagPt M y) :
    (homWeight M U x la σ).φ (flagIdx M la j) y = (flagWeight X (U (goodOf c σ)) x la).φ j z := by sorry

alias «GlobalTheory».«CompHS».«homWeight_φ» := P2M_GlobalTheory_CompHS_homWeight___59fcca3811df
