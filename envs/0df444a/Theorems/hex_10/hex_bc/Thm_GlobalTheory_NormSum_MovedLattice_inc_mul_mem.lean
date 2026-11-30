-- Prove2me | Theorems.hex_10.hex_bc.Thm_GlobalTheory_NormSum_MovedLattice_inc_mul_mem
-- name    : GlobalTheory.NormSum.MovedLattice.inc_mul_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:01:39.076248+00:00
-- url     : https://prove2.me/theorems/10bcae96-11a4-5389-b6f2-56dc6d464f7c
-- title:
--   Moved Lattice: inc mul mem
-- statement:
--   The Moved Lattice construction uses the inc mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmThetaLatticePointMemThetaLatticeOfAdelic.lean#L42-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmThetaLatticePointMemThetaLatticeOfAdelic.lean#L42-L55

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_84.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaLatticePointMemThetaLatticeOfAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.MovedLattice

theorem GlobalTheory.NormSum.MovedLattice.inc_mul_mem (D : D7) {cc : Ideal (𝓞 D.host.K)} (h : cc ≠ ⊥) {j : D.host.E}
    (hj : j ∈ (ext D cc * D.host.AA0)⁻¹) {y : AE D} (hy : y ∈ IhE D cc) : inc D j * y ∈ OhE D := by sorry
