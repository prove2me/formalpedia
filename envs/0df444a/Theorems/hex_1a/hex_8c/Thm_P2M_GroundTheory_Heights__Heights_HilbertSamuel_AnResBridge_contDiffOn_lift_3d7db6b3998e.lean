-- Prove2me | Theorems.hex_1a.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_contDiffOn_lift_3d7db6b3998e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_contDiffOn_lift_3d7db6b3998e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:16:09.612958+00:00
-- url     : https://prove2.me/theorems/1a8c1c86-8099-549d-9b8a-28228f93b9c5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge cont Diff On lift 3d7db6b3998e: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge cont Diff On lift 3d7db6b3998e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge cont Diff On lift 3d7db6b3998e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge cont Diff On lift 3d7db6b3998e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgePot.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgePot.lean#L22-L25

import Mathlib
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_30.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgePot
import Theorems.hex_2f.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_Geo_contDiffOn_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial ReciprocityTheory.AnForm.M Filter Topology MeasureTheory
open scoped ContDiff
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
variable {P J : Ideal (MRing ι)} {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_contDiffOn_lift_3d7db6b3998e (R : AnRes P J e) (x : R.X) (j : Fin R.A.n) :
    ContDiffOn ℝ ∞ (fun y => R.lift x ((R.A.chart j).symm y))
      ((R.A.chart j).target ∩ (R.A.chart j).symm ⁻¹' R.U x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResBridge».«contDiffOn_lift» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_contDiffOn_lift_3d7db6b3998e
