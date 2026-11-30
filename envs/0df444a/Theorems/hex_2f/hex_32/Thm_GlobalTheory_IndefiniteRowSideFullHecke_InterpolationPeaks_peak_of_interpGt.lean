-- Prove2me | Theorems.hex_2f.hex_32.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InterpolationPeaks_peak_of_interpGt
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.InterpolationPeaks.peak_of_interpGt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:01:54.533797+00:00
-- url     : https://prove2.me/theorems/2f32f46e-6b91-5c24-a8ef-ddc9aae94cc0
-- title:
--   Interpolation Peaks: peak of interp Gt
-- statement:
--   The Interpolation Peaks construction uses the peak of interp Gt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/PoincareCuspForms/InterpolationPeaks.lean#L109-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/PoincareCuspForms/InterpolationPeaks.lean#L109-L115

import Mathlib
import Definitions.hex_b0.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BasePsiLeviLowerBound
import Definitions.hex_de.hex_ee.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_InterpolationPeaks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.InterpolationPeaks
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
open MeasureTheory Topology
open scoped ContDiff ENNReal
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (E)
variable {E}

theorem GlobalTheory.IndefiniteRowSideFullHecke.InterpolationPeaks.peak_of_interpGt (h : InterpGtStatement E) (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa)
    (hd : PropDisc X) (hm : ModeBound X)
    (hq : HasMargin X Xa.Fp Xa.L (fun x => tFac Xa * Xa.ps0 x) (bExp X)) (j : Fin Fl.δ) :
    ∃ P ∈ X.SSgt Xa.Fp Xa.c1, ∀ j', P (Fl.xs j') ≠ 0 ↔ j' = j := by sorry
