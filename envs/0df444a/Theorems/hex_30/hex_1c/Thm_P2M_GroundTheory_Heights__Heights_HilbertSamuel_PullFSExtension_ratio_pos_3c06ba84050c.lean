-- Prove2me | Theorems.hex_30.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_ratio_pos_3c06ba84050c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_ratio_pos_3c06ba84050c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:04:53.382815+00:00
-- url     : https://prove2.me/theorems/301c1980-9c26-471c-bbcd-d666e4104d5e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension ratio pos 3c06ba84050c: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension ratio pos 3c06ba84050c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension ratio pos 3c06ba84050c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension ratio pos 3c06ba84050c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullFSExtension.lean#L186-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullFSExtension.lean#L186-L188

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
variable {Ω : Type} [Field Ω] [CharZero Ω] {x : Ix κ → Ω} {e : Fin (D + 1) → Ix κ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_ratio_pos_3c06ba84050c (hBP : ProjFrameBasePtFree.Statement) (hfr : IsProjFrame x e) {z : Ix κ → ℂ}
    (hz : z ∈ pts (coordIdeal ℤ x)) : 0 < ratio e z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullFSExtension».«ratio_pos» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_ratio_pos_3c06ba84050c
