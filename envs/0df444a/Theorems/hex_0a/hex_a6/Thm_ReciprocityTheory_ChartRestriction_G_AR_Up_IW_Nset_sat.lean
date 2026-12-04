-- Prove2me | Theorems.hex_0a.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_Nset_sat
-- name    : ReciprocityTheory.ChartRestriction.G.AR.Up.IW.Nset_sat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:07:35.715618+00:00
-- url     : https://prove2.me/theorems/0aa63aff-c2a6-59e0-b54a-af36d9271a64
-- title:
--   IW: Nset sat
-- statement:
--   The IW construction uses the Nset sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/InterpStatementPfP.lean#L159-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/InterpStatementPfP.lean#L159-L183

import Definitions.hex_11.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfO
import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfB
import Definitions.hex_50.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.IW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
  Metric
open scoped ContDiff ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem ReciprocityTheory.ChartRestriction.G.AR.Up.IW.Nset_sat (x1 : Frame X.Ψ r) {Δ : Frame X.Ψ r → ℂ} {zOf : Frame X.Ψ r → V (nd X)}
    {bOf : Frame X.Ψ r → Frame X.Ψ r}
    (hdec : ∀ x ∈ X.dom, Δ x ≠ 0 → zOf x ∈ OmF X x1 ∧ bOf x ∈ Bor X.Ψ r ∧
      x = rmul (cpt X x1 (zOf x)) (bOf x))
    (hlast : ∀ z ∈ OmF X x1, ∀ b ∈ Bor X.Ψ r, Δ (rmul (cpt X x1 z) b) ≠ 0 ∧
      zOf (rmul (cpt X x1 z) b) = z ∧ bOf (rmul (cpt X x1 z) b) = b)
    (ρ : ℝ) {x : Frame X.Ψ r} (hx : x ∈ X.dom) {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r) :
    rmul x b ∈ Nset X Δ zOf ρ ↔ x ∈ Nset X Δ zOf ρ := by sorry
