-- Prove2me | Theorems.hex_43.hex_a4.Thm_GlobalTheory_GaussExt_pow_le_factorial
-- name    : GlobalTheory.GaussExt.pow_le_factorial
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T07:41:28.497864+00:00
-- url     : https://prove2.me/theorems/43a4f6d5-6d2f-576a-a1ed-6f7efa10b028
-- title:
--   Gauss Ext: pow le factorial
-- statement:
--   The Gauss Ext construction uses the pow le factorial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaussNormExtensionAcris.lean#L137-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaussNormExtensionAcris.lean#L137-L168

import Mathlib
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_8f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorGaussNormUltrametricStatement
import Definitions.hex_05.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorGaussNormMulStatement
import Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltNormUltrametricEqZeroStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_3b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaussNormExtensionAcris
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GaussExt
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc Filter Topology
open scoped Formalism.Per

theorem GlobalTheory.GaussExt.pow_le_factorial {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] (N : R → ℝ)
    (h0 : ∀ x, 0 ≤ N x ∧ N x ≤ 1) (h1 : N 1 = 1)
    (hadd : ∀ x y, N (x + y) ≤ max (N x) (N y))
    (hmul : ∀ x y, N (x * y) = N x * N y) (hp : N p < 1) (n : ℕ) :
    N p ^ n ≤ N (n.factorial : R) := by sorry
