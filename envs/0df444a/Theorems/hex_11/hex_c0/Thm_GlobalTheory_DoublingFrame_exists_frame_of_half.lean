-- Prove2me | Theorems.hex_11.hex_c0.Thm_GlobalTheory_DoublingFrame_exists_frame_of_half
-- name    : GlobalTheory.DoublingFrame.exists_frame_of_half
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:48:21.053901+00:00
-- url     : https://prove2.me/theorems/11c00516-15bb-5971-aa4d-ab5e8e2ce3c1
-- title:
--   Doubling Frame: exists frame of half
-- statement:
--   The Doubling Frame construction uses the exists frame of half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualRiemannFramedCharts.lean#L304-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualRiemannFramedCharts.lean#L304-L369

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_c9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodChartDualRiemannStatement
import Definitions.hex_e4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicLogOnConvex
import Definitions.hex_6c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormFderivLeOfClosedBallSubset
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_f1.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRiemannFramedCharts
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov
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
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat IsMetric cov IsFactor IsPeriodMap transl per)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.DoublingFrame
open Metric

theorem GlobalTheory.DoublingFrame.exists_frame_of_half {E F J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {B : Set E} {v₀ : E} (hv : v₀ ∈ B)
    (U : J → Set (E × F)) (c G : J → J → E × F → ℂ) (h : E × F → E × F)
    (hh : h = fun P => (P.1, (2 : ℂ)⁻¹ • P.2)) (hU : ∀ i, IsOpen (B ×ˢ univ ∩ U i))
    (hcov : ∀ P ∈ B ×ˢ (univ : Set F), ∃ i, P ∈ U i)
    (hc : ∀ i j, DifferentiableOn ℂ (c i j) (B ×ˢ univ ∩ U i ∩ U j))
    (hc0 : ∀ i j, ∀ P ∈ B ×ˢ (univ : Set F), P ∈ U i → P ∈ U j → c i j P ≠ 0)
    (hcm : ∀ i j l, ∀ P ∈ B ×ˢ (univ : Set F), P ∈ U i → P ∈ U j → P ∈ U l → c i j P * c j l P = c i l P)
    (hG : ∀ b a, DifferentiableOn ℂ (G b a) (B ×ˢ univ ∩ U b ∩ h ⁻¹' U a) ∧
      ∀ Q ∈ B ×ˢ univ ∩ U b ∩ h ⁻¹' U a, G b a Q ≠ 0)
    (hGc : ∀ b a b' a', ∀ Q ∈ B ×ˢ (univ : Set F), Q ∈ U b → Q ∈ U b' → h Q ∈ U a → h Q ∈ U a' →
      G b a Q * c a a' (h Q) ^ 4 = c b b' Q * G b' a' Q) :
    ∃ r > 0, ball v₀ r ⊆ B ∧ ∃ f : J → E × F → ℂ, ∀ i,
      DifferentiableOn ℂ (f i) (ball v₀ r ×ˢ univ ∩ U i) ∧
      ∀ P ∈ ball v₀ r ×ˢ univ ∩ U i, f i P ≠ 0 ∧ ∀ j, P ∈ U j → f i P = c i j P * f j P := by sorry
