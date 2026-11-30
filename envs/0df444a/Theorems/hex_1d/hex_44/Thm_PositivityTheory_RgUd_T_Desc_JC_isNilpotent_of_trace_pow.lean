-- Prove2me | Theorems.hex_1d.hex_44.Thm_PositivityTheory_RgUd_T_Desc_JC_isNilpotent_of_trace_pow
-- name    : PositivityTheory.RgUd.T.Desc.JC.isNilpotent_of_trace_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:49:59.374417+00:00
-- url     : https://prove2.me/theorems/1d44b287-9a82-5bcb-b389-e215c2e2f263
-- title:
--   JC: is Nilpotent of trace pow
-- statement:
--   The JC construction uses the is Nilpotent of trace pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/CharpolyNilpotence/IsNilpotentAevalCharpoly.lean#L18-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/CharpolyNilpotence/IsNilpotentAevalCharpoly.lean#L18-L65

import Definitions.hex_05.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVan
import Definitions.hex_e7.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_CharpolyNilpotence_IsNilpotentAevalCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.JC
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc
variable {k : Type} [Field k] {n : ℕ}

theorem PositivityTheory.RgUd.T.Desc.JC.isNilpotent_of_trace_pow [CharZero k] (A : Matrix (Fin n) (Fin n) k)
    (h : ∀ m, 1 ≤ m → trace (A ^ m) = 0) : IsNilpotent A := by sorry
