-- Prove2me | Theorems.hex_31.hex_56.Thm_GlobalTheory_AinfK_red_eq_iff
-- name    : GlobalTheory.AinfK.red_eq_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:33:00.45747+00:00
-- url     : https://prove2.me/theorems/3156260c-8896-5414-a8bd-8b3bb5c79012
-- title:
--   Ainf K: red eq iff
-- statement:
--   The Ainf K construction uses the red eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfInAMul.lean#L340-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfInAMul.lean#L340-L341

import Mathlib
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowEqOfRoot
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKReal GlobalTheory.Prism IsLocalRing Formalism.BasicNotions.Examples₂.LB
open scoped Formalism.Per TensorProduct
open GlobalTheory GlobalTheory.AinfK
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
variable {K}
variable {π : ↥(OL K)} (hπ : Irreducible π)
include hπ

theorem GlobalTheory.AinfK.red_eq_iff (x y : AK K) : red K x = red K y ↔ inO K π ∣ x - y := by sorry
