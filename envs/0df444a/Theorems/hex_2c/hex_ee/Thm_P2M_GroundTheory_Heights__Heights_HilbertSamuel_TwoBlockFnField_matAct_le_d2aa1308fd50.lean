-- Prove2me | Theorems.hex_2c.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockFnField_matAct_le_d2aa1308fd50
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockFnField_matAct_le_d2aa1308fd50
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:25:24.483506+00:00
-- url     : https://prove2.me/theorems/2cee0419-0ee7-5522-89c3-d24cd3fb409d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Fn Field mat Act le d2aa1308fd50: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Fn Field mat Act le d2aa1308fd50
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Fn Field mat Act le d2aa1308fd50 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Fn Field mat Act le d2aa1308fd50 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockFnField.lean#L16-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockFnField.lean#L16-L36

import Mathlib
import Definitions.hex_6a.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockFnField
import Definitions.hex_de.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStA
import Definitions.hex_4a.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockFnField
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockFnField_matAct_le_d2aa1308fd50 {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] (x : Ix κ → Ω)
    (A : Matrix (Ix κ) (Ix κ) ℚ) :
    blockFnField (ι := GlobalTheory κ) (matAct A x) ≤ blockFnField (ι := GlobalTheory κ) x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockFnField».«matAct_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockFnField_matAct_le_d2aa1308fd50
