-- Prove2me | Theorems.hex_17.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_vertR_eq_vertCycleNum_931547ae38c4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_vertR_eq_vertCycleNum_931547ae38c4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:29:21.363322+00:00
-- url     : https://prove2.me/theorems/176af8b1-a879-5198-ae9b-73ee73e3e02a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel vert R eq vert Cycle Num 931547ae38c4: P2 M Ground Theory Heights  Heights Hilbert Samuel vert R eq vert Cycle Num 931547ae38c4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel vert R eq vert Cycle Num 931547ae38c4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel vert R eq vert Cycle Num 931547ae38c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/TwoBlockCycle.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/TwoBlockCycle.lean#L24-L26

import Mathlib
import Definitions.hex_fd.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockModel
import Definitions.hex_e3.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_IsRatSectionOn
import Definitions.hex_38.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockCycle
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_vertR_eq_vertCycleNum_931547ae38c4 (P : Ideal (MRing ι)) {n : ℕ} (L : Fin n → HermLine ι) (s : MRing ι) :
    ReciprocityTheory.ChartRestriction.G.AI.I2.vertR P L s = vertCycleNum P s (fun j => (L j).a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«vertR_eq_vertCycleNum» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_vertR_eq_vertCycleNum_931547ae38c4
