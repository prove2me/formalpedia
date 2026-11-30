-- Prove2me | Theorems.hex_26.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_contDiffAt_ratio_30447269e2cc
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_contDiffAt_ratio_30447269e2cc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:02:39.07114+00:00
-- url     : https://prove2.me/theorems/26f2f322-f9ff-5cf5-a7c2-29a951b1adce
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension cont Diff At ratio 30447269e2cc: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension cont Diff At ratio 30447269e2cc
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension cont Diff At ratio 30447269e2cc construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension cont Diff At ratio 30447269e2cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullFSExtension.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullFSExtension.lean#L90-L93

import Mathlib
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_68.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameBasePtFree
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_af.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFSExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4 ProjLine
open scoped Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullFSExtension
variable {κ : Type} [Fintype κ] {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_contDiffAt_ratio_30447269e2cc (e : Fin (D + 1) → Ix κ) {z : Ix κ → ℂ} (hz : z ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (ratio e) z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullFSExtension».«contDiffAt_ratio» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_contDiffAt_ratio_30447269e2cc
