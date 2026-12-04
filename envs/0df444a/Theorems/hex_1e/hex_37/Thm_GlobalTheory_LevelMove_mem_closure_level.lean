-- Prove2me | Theorems.hex_1e.hex_37.Thm_GlobalTheory_LevelMove_mem_closure_level
-- name    : GlobalTheory.LevelMove.mem_closure_level
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:03:56.544315+00:00
-- url     : https://prove2.me/theorems/1e375e4b-4282-5666-a82a-156d53f21c14
-- title:
--   Level Move: mem closure level
-- statement:
--   The Level Move construction uses the mem closure level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ExistsLatticePart.lean#L68-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ExistsLatticePart.lean#L68-L100

import Mathlib
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_20.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_RigidAndInjective
import Definitions.hex_70.hex_54.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsLatticePart
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.LevelMove
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
  {c : Coeff l} {k : Type} [Field k] {bF : c.F →+* k} (a : ArcIn D l (RingHom.id c.F) k bF)

theorem GlobalTheory.LevelMove.mem_closure_level (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing k) F]
    (x : TF (R := k) F ⟶ a.D₀.P.A) (hx : letI := H.starRing; ∀ m ∈ l.Mb, x ≫ a.oa.onB.act m = 1) :
    x ∈ Subgroup.closure ({z | ∃ χ, z = toUnit _ ≫ a.D₀.c χ} ∪
      {z | ∃ v ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La), ∃ q₀ : QkPt a.D₀ F l.M,
        QkExt (algebraMap (FractionRing k) F) (a.eta v) q₀ ∧ z = q₀.g.b}) := by sorry
