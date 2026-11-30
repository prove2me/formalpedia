-- Prove2me | Theorems.hex_40.hex_fb.Thm_GlobalTheory_FrameAdjDown_corr_down
-- name    : GlobalTheory.FrameAdjDown.corr_down
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:32:54.503931+00:00
-- url     : https://prove2.me/theorems/40fb802e-c64c-5178-b546-992c1b9d2c2e
-- title:
--   Frame Adj Down: corr down
-- statement:
--   The Frame Adj Down construction uses the corr down property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/AdjointSeriesFramesPullback.lean#L49-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/AdjointSeriesFramesPullback.lean#L49-L78

import Mathlib
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_04.hex_74.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartPrimTrPfA
import Definitions.hex_16.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartPf
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdjointnessSeriesOfFrames
import Definitions.hex_b2.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_AdjointSeriesFramesPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open MvPolynomial (X)
open GlobalTheory GlobalTheory.FrameAdjDown
variable {X0 X' Y Z A A' : Scheme.{0}} {L : LB X0} {L' : LB X'} {F : X' ⟶ X0} {K K₂ : Type} [Fintype K] [Fintype K₂]

theorem GlobalTheory.FrameAdjDown.corr_down (hL : L.IsLB) (hL' : L'.IsLB) (w : LB.Iso L' (L.pull F))
    {ψ : K → (A ⟶ X0)} {ψ' : K → (A' ⟶ X')} {ε : K → ℤ} {U : A' ⟶ A} (hψ : ∀ k, ψ' k ≫ F = U ≫ ψ k)
    {g : LB.Gen (LB.LinComb L ψ ε)} {g' : LB.Gen (LB.LinComb L' ψ' ε)} (hg : PMaps w ψ' ψ ε g' g U)
    {φ : K₂ → (Y ⟶ X0)} {φ' : K₂ → (Y ⟶ X')} {δ : K₂ → ℤ} {e : LB.Gen (LB.LinComb L φ δ)}
    {e' : LB.Gen (LB.LinComb L' φ' δ)} {c : LB.Gen (LB.LinComb L (fun k => φ' k ≫ F) δ)}
    (hc : LB.Gen.Corr L _ _ _ _ c e) (hm : LB.Gen.Maps (LB.linCombIso w φ' δ) e' (flatGen L F φ' δ c))
    {l : Y ⟶ A} {l' : Y ⟶ A'} (hl : l' ≫ U = l) (σ₁ σ₂ : Y ⟶ Y) (u : Γ(Y, ⊤)ˣ)
    (hF : ∀ (V : Type) [CommGroup V] (h : (Y ⟶ X') → V),
      (∏ k, h (l' ≫ ψ' k) ^ ε k) * ∏ k, h (σ₁ ≫ φ' k) ^ δ k = ∏ k, h (σ₂ ≫ φ' k) ^ δ k)
    (H : LB.Gen.Corr L _ _ _ _ (LB.mulGen L _ _ _ _ (LB.pullGen L _ _ g l) (LB.pullGen L _ _ e σ₁))
      (scl u (LB.pullGen L _ _ e σ₂))) :
    LB.Gen.Corr L' _ _ _ _ (LB.mulGen L' _ _ _ _ (LB.pullGen L' _ _ g' l') (LB.pullGen L' _ _ e' σ₁))
      (scl u (LB.pullGen L' _ _ e' σ₂)) := by sorry
