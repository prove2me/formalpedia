-- Prove2me | Theorems.hex_45.hex_e7.Thm_GlobalTheory_InertiaEigenvalues_isHausdorff_Z_of_finiteFree
-- name    : GlobalTheory.InertiaEigenvalues.isHausdorff_Z_of_finiteFree
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:29:39.372345+00:00
-- url     : https://prove2.me/theorems/45e7c620-5715-4037-9197-8f762a7e5bd4
-- title:
--   Inertia Eigenvalues: is Hausdorff Z of finite Free
-- statement:
--   The Inertia Eigenvalues construction uses the is Hausdorff Z of finite Free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsHausdorffInvariantsQuotientOfFiniteFree.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsHausdorffInvariantsQuotientOfFiniteFree.lean#L56-L61

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_90.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsHausdorffInvariantsQuotientOfFiniteFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InertiaEigenvalues
open PowerSeries GlobalTheory.BK

theorem GlobalTheory.InertiaEigenvalues.isHausdorff_Z_of_finiteFree : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (η H : ℕ) (D : BKDat O K l e a ι η H), GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction.FiniteFree D → IsHausdorff (Ideal.span {(l : O)}) D.Z := by sorry
