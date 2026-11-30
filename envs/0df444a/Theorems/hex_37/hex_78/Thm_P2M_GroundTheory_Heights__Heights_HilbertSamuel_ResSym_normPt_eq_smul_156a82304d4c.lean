-- Prove2me | Theorems.hex_37.hex_78.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_normPt_eq_smul_156a82304d4c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_normPt_eq_smul_156a82304d4c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:15:58.780856+00:00
-- url     : https://prove2.me/theorems/3778322e-29aa-5a02-b49f-16a84affe36e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym norm Pt eq smul 156a82304d4c: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym norm Pt eq smul 156a82304d4c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym norm Pt eq smul 156a82304d4c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym norm Pt eq smul 156a82304d4c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymMeasure.lean#L66-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymMeasure.lean#L66-L73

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
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_normPt_eq_smul_156a82304d4c (z : J → ℂ) : ∃ a : ℂ, a ≠ 0 ∧ normPt z = a • z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResSym».«normPt_eq_smul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_normPt_eq_smul_156a82304d4c
