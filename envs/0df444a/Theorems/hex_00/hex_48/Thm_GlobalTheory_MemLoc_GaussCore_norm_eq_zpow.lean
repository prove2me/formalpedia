-- Prove2me | Theorems.hex_00.hex_48.Thm_GlobalTheory_MemLoc_GaussCore_norm_eq_zpow
-- name    : GlobalTheory.MemLoc.GaussCore.norm_eq_zpow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:29:52.145633+00:00
-- url     : https://prove2.me/theorems/00488c16-4d35-5f97-9cb4-e9190a68f098
-- title:
--   Gauss Core: norm eq zpow
-- statement:
--   The Gauss Core construction uses the norm eq zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowNorm.lean#L153-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowNorm.lean#L153-L225

import Mathlib
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_f5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisToBdRPlusInjective
import Definitions.hex_82.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaussNormExtensionAcrisStatement
import Definitions.hex_e9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisNormOfNonzeroStatement
import Definitions.hex_6b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisGaussNormEventuallyMonomialStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_52.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.GaussCore
variable {l : ℕ} [Fact l.Prime]
set_option allowUnsafeReducibility true
attribute [local irreducible] Per.Acris Per.Bcris

theorem GlobalTheory.MemLoc.GaussCore.norm_eq_zpow : ∀ (l : ℕ) [Fact l.Prime] (C : Core l) (a b : Per.Acris l) (x : Om l),
    b ≠ 0 → x ≠ 0 → C.j a = C.o x * C.j b → ∃ k : ℤ, ‖x‖ = (l : ℝ) ^ k := by sorry
