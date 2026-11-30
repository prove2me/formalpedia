-- Prove2me | Theorems.hex_32.hex_5b.Thm_GlobalTheory_MaxCusp_sum_hermSingle
-- name    : GlobalTheory.MaxCusp.sum_hermSingle
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:43:01.20587+00:00
-- url     : https://prove2.me/theorems/325b04a7-bff4-5399-bcd2-bc3867cf5465
-- title:
--   Max Cusp: sum herm Single
-- statement:
--   The Max Cusp construction uses the sum herm Single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsLZBasis.lean#L57-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsLZBasis.lean#L57-L63

import Mathlib
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHermOfMemLZ
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable (ι : Type) (d : ℕ)
variable {ι d}

theorem GlobalTheory.MaxCusp.sum_hermSingle (b : hermSub ι d) :
    b = ∑ i0, ∑ k0, hermSingle i0 k0 (fun τ => b.1 τ i0 k0 / 2) := by sorry
