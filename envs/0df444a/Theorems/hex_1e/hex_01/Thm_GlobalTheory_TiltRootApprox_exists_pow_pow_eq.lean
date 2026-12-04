-- Prove2me | Theorems.hex_1e.hex_01.Thm_GlobalTheory_TiltRootApprox_exists_pow_pow_eq
-- name    : GlobalTheory.TiltRootApprox.exists_pow_pow_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:41:48.928778+00:00
-- url     : https://prove2.me/theorems/1e01a217-1692-5121-9941-77bd8d42530f
-- title:
--   Tilt Root Approx: exists pow pow eq
-- statement:
--   The Tilt Root Approx construction uses the exists pow pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiltRootOfUnityApproxRatio.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiltRootOfUnityApproxRatio.lean#L25-L36

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_7c.hex_72.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorRes
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltNormUltrametricEqZero
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_e3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiltRootOfUnityApproxRatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PMon.Gauss
open scoped Formalism.Per
open GlobalTheory GlobalTheory.TiltRootApprox
open Ideal
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.TiltRootApprox.exists_pow_pow_eq {M : Type*} [Monoid M] {ξ : M} {n : ℕ} (hn : 0 < n) (hl : ¬ l ∣ n)
    (h : ξ ^ n = 1) : ∃ o : ℕ, 0 < o ∧ ξ ^ (l ^ o) = ξ := by sorry
