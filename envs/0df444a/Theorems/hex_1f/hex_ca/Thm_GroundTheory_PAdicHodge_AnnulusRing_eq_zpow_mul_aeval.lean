-- Prove2me | Theorems.hex_1f.hex_ca.Thm_GroundTheory_PAdicHodge_AnnulusRing_eq_zpow_mul_aeval
-- name    : GroundTheory.PAdicHodge.AnnulusRing.eq_zpow_mul_aeval
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T06:46:19.803165+00:00
-- url     : https://prove2.me/theorems/1fca7712-9f0e-5fcd-a59b-3820b239d781
-- title:
--   Annulus Ring: eq zpow mul aeval
-- statement:
--   The Annulus Ring construction uses the eq zpow mul aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaAnnulusBezout.lean#L117-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaAnnulusBezout.lean#L117-L129

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Definitions.hex_ec.hex_d1.Def_GroundTheory_PAdicHodge_RobbaPreparation
import Definitions.hex_af.hex_44.Def_GroundTheory_PAdicHodge_RobbaAnnulusBezout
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
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent Polynomial
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.AnnulusRing
variable {I : Set ℝ} [Fact (∃ ρ ∈ I, 0 < ρ)]

theorem GroundTheory.PAdicHodge.AnnulusRing.eq_zpow_mul_aeval (P : AnnulusRing K I) {L H : ℤ}
    (hsupp : ∀ n, (n < L ∨ H < n) → P.coeff n = 0) :
    ∃ p : K[X], P = ((unitT ^ L : (AnnulusRing K I)ˣ) : AnnulusRing K I) * aeval T p := by sorry
