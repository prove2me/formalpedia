-- Prove2me | Theorems.hex_3b.hex_45.Thm_GlobalTheory_CompHS_mem_flagIdx
-- name    : GlobalTheory.CompHS.mem_flagIdx
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:35.554239+00:00
-- url     : https://prove2.me/theorems/3b4561b1-d084-5d13-97d4-bd9b66a4da16
-- title:
--   Comp HS: mem flag Idx
-- statement:
--   The Comp HS construction uses the mem flag Idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsHomWeightHomWeight.lean#L96-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsHomWeightHomWeight.lean#L96-L99

import Mathlib
import Definitions.hex_ce.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolMeasureOfAdd
import Definitions.hex_f5.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomWeightHomWeight
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.CompHS.mem_flagIdx {j : X.F.J} :
    y ∈ ptsIn M.str σ ((Lmod M la).U (flagIdx M la j)) ↔ ⊤ ≤ (y.1 ≫ toFlag M) ⁻¹ᵁ X.F.U j := by sorry
