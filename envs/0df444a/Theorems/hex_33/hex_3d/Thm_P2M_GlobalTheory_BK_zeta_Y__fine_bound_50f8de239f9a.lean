-- Prove2me | Theorems.hex_33.hex_3d.Thm_P2M_GlobalTheory_BK_zeta_Y__fine_bound_50f8de239f9a
-- name    : P2M_GlobalTheory_BK_zeta_Y__fine_bound_50f8de239f9a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:05:01.903133+00:00
-- url     : https://prove2.me/theorems/333d0bf7-0439-5ef9-97ca-1c906c9f9348
-- title:
--   P2 M Global Theory BK zeta Y  fine bound 50f8de239f9a: P2 M Global Theory BK zeta Y  fine bound 50f8de239f9a
-- statement:
--   The P2 M Global Theory BK zeta Y  fine bound 50f8de239f9a construction uses the P2 M Global Theory BK zeta Y  fine bound 50f8de239f9a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinZetaFineBoundSecondBasis.lean#L12-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinZetaFineBoundSecondBasis.lean#L12-L48

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_0d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinIntegralityComputationStatement
import Definitions.hex_86.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZetaSeriesHigherTermsMemLPowBreuilKisinStatement
import Definitions.hex_61.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulConnectionSeriesTermMemLatticeStatement
import Definitions.hex_a4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XPowSmulMemPrimePowAddFiltrationPhiModuleStatement
import Definitions.hex_37.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinZetaFineBoundSecondBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.BK

theorem P2M_GlobalTheory_BK_zeta_Y__fine_bound_50f8de239f9a : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (η H : ℕ) (D : BKDat O K l e a ι η H), 1 ≤ η → η < H → 14 * H < l → ∀ y ∈ D.Y', ∃ p ∈ D.L, ∃ f ∈ D.FilMM (10 * H), D.zeta y = (l : K) ^ (l - 14 * H) • p + ((l : K) ^ (3 * H))⁻¹ • f := by sorry

alias «GlobalTheory».«BK».«zeta_Y'_fine_bound» := P2M_GlobalTheory_BK_zeta_Y__fine_bound_50f8de239f9a
