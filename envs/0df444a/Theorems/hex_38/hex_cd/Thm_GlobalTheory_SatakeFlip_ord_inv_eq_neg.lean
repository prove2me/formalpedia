-- Prove2me | Theorems.hex_38.hex_cd.Thm_GlobalTheory_SatakeFlip_ord_inv_eq_neg
-- name    : GlobalTheory.SatakeFlip.ord_inv_eq_neg
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:33:41.931384+00:00
-- url     : https://prove2.me/theorems/38cd9f60-a82e-4546-a589-8399b392dd7b
-- title:
--   Satake Flip: ord inv eq neg
-- statement:
--   The Satake Flip construction uses the ord inv eq neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIsBorelSphRevInv.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIsBorelSphRevInv.lean#L62-L65

import Mathlib
import Definitions.hex_1b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasBoundedSumsOne
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsBorelSphRevInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound Matrix
open GlobalTheory GlobalTheory.SatakeFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem GlobalTheory.SatakeFlip.ord_inv_eq_neg (x : kˣ) : ord k x⁻¹ = -ord k x := by sorry
