-- Prove2me | Theorems.hex_29.hex_e3.Thm_PositivityTheory_RgUd_T_Nil_Four_Phi2_quadratic_form_vanishes_nilpotent
-- name    : PositivityTheory.RgUd.T.Nil.Four.Phi2.quadratic_form_vanishes_nilpotent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T09:25:07.76385+00:00
-- url     : https://prove2.me/theorems/29e38530-b251-59a0-ad85-ac6ccf44a0bb
-- title:
--   Phi2: quadratic form vanishes nilpotent
-- statement:
--   The Phi2 construction uses the quadratic form vanishes nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/FourierTransforms/FourierTransformPreservesCompact.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/FourierTransforms/FourierTransformPreservesCompact.lean#L18-L18

import Definitions.hex_f4.hex_35.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_CharacteristicFunctionIntegralApply
import Definitions.hex_3a.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_FourierTransformPreservesCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Four PositivityTheory.RgUd.T.Nil.Four.Phi2
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
  {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.T.Nil.Four.Phi2.quadratic_form_vanishes_nilpotent {w : Matrix (Fin n) (Fin n) k} (hw : w ∈ B0 Z) : qL Z w = 0 := by sorry
