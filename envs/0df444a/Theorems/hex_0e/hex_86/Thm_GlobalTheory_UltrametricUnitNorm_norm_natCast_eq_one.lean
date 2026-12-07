-- Prove2me | Theorems.hex_0e.hex_86.Thm_GlobalTheory_UltrametricUnitNorm_norm_natCast_eq_one
-- name    : GlobalTheory.UltrametricUnitNorm.norm_natCast_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:16:05.888294+00:00
-- url     : https://prove2.me/theorems/0e86051f-9c48-5cba-8a83-97f954f67d6b
-- title:
--   Ultrametric Unit Norm: norm nat Cast eq one
-- statement:
--   The Ultrametric Unit Norm construction uses the norm nat Cast eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RootEqOfNormSubLtOne.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RootEqOfNormSubLtOne.lean#L61-L65

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_87.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormSubLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UltrametricUnitNorm

theorem GlobalTheory.UltrametricUnitNorm.norm_natCast_eq_one {l : ℕ} [hl : Fact (Nat.Prime l)] {m : ℕ} (hlm : ¬l ∣ m) :
    ‖(m : PadicAlgCl l)‖ = 1 := by sorry
