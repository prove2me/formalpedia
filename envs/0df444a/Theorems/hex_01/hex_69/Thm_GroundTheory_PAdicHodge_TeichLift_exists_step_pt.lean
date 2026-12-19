-- Prove2me | Theorems.hex_01.hex_69.Thm_GroundTheory_PAdicHodge_TeichLift_exists_step_pt
-- name    : GroundTheory.PAdicHodge.TeichLift.exists_step_pt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:08:27.451861+00:00
-- url     : https://prove2.me/theorems/0169a4d9-2e44-5488-b0ee-3013c7bf3703
-- title:
--   Teich Lift: exists step pt
-- statement:
--   The Teich Lift construction uses the exists step pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/PtEvalPtProdEqZeroOfMem.lean#L48-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/PtEvalPtProdEqZeroOfMem.lean#L48-L91

import Mathlib
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
import Definitions.hex_32.hex_a4.Def_GroundTheory_PAdicHodge_ExtRobbaBezout
import Definitions.hex_49.hex_4a.Def_GroundTheory_PAdicHodge_PtEvalPtProdEqZeroOfMem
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
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0} [CompleteSpace L] [IsAlgClosed L]

theorem GroundTheory.PAdicHodge.TeichLift.exists_step_pt {P Q : T.Pt} {δ : ℝ} (hrad : T.ptRad Q.1 = T.ptRad P.1) (hδ : δ < T.ptRad P.1)
    (hv : ‖T.ptE P.2 (Q.1 : Γ)‖ ≤ δ) :
    ∃ (q : T.int) (z : L) (V : Γ), IsUnit q ∧ ‖z‖ ≤ δ ∧ V ∈ T.int ∧
      (Q.1 : Γ) = P.1 * q + T.teich z * V := by sorry
