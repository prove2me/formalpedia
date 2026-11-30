-- Prove2me | Theorems.hex_00.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_dV_pos_of_isOpen_5a5150769ec5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_dV_pos_of_isOpen_5a5150769ec5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:25:04.133654+00:00
-- url     : https://prove2.me/theorems/00a3dea0-2197-5fcc-9f52-487ccaccb926
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym d V pos of is Open 5a5150769ec5: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym d V pos of is Open 5a5150769ec5
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym d V pos of is Open 5a5150769ec5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym d V pos of is Open 5a5150769ec5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymMeasure.lean#L326-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymMeasure.lean#L326-L353

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_af.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymMeasure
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResSym
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M
open scoped ENNReal
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_dV_pos_of_isOpen_5a5150769ec5 (d : HSMDatum D Ω κ) {S : Set d.R.X} (hS : IsOpen S) (hne : S.Nonempty) :
    0 < d.dV S := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResSym».«dV_pos_of_isOpen» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_dV_pos_of_isOpen_5a5150769ec5
