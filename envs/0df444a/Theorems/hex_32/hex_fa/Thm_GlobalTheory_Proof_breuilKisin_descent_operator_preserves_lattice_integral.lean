-- Prove2me | Theorems.hex_32.hex_fa.Thm_GlobalTheory_Proof_breuilKisin_descent_operator_preserves_lattice_integral
-- name    : GlobalTheory.Proof.breuilKisin_descent_operator_preserves_lattice.integral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:20:10.211823+00:00
-- url     : https://prove2.me/theorems/32fa29b6-ff60-4ef9-b90c-259e48a7c51e
-- title:
--   breuil Kisin descent operator preserves lattice: integral
-- statement:
--   The breuil Kisin descent operator preserves lattice construction uses the integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinDescentOperatorPreservesLattice.lean#L11-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinDescentOperatorPreservesLattice.lean#L11-L36

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_0d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinIntegralityComputationStatement
import Definitions.hex_ea.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentOperatorPreservesLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.breuilKisin_descent_operator_preserves_lattice

theorem GlobalTheory.Proof.breuilKisin_descent_operator_preserves_lattice.integral : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (η H : ℕ) (D : BKDat O K l e a ι η H), η < H → 10 * H + 2 ≤ l → GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction.Integral D := by sorry
