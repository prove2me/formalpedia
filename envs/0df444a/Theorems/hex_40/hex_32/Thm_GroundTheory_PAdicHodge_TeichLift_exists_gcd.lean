-- Prove2me | Theorems.hex_40.hex_32.Thm_GroundTheory_PAdicHodge_TeichLift_exists_gcd
-- name    : GroundTheory.PAdicHodge.TeichLift.exists_gcd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T06:45:58.636062+00:00
-- url     : https://prove2.me/theorems/40322f77-7002-52c3-b64d-449b13d1687e
-- title:
--   Teich Lift: exists gcd
-- statement:
--   The Teich Lift construction uses the exists gcd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ToUntiltFieldEqZeroIff.lean#L309-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ToUntiltFieldEqZeroIff.lean#L309-L342

import Mathlib
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]
variable (hRE : T.RootExists)
include hRE

theorem GroundTheory.PAdicHodge.TeichLift.exists_gcd {x y : T.RobbaExt ρ0} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ (d x' y' : T.RobbaExt ρ0), d ≠ 0 ∧ x = d * x' ∧ y = d * y' ∧
      ∀ Q : T.Pt, ∀ hQ : T.ptRad Q.1 ≤ (ρ0 : ℝ) / 2,
        ¬ (T.ptEval Q.2 (hQ.trans (half_le_self ρ0.2.1.le)) x' = 0 ∧
          T.ptEval Q.2 (hQ.trans (half_le_self ρ0.2.1.le)) y' = 0) := by sorry
