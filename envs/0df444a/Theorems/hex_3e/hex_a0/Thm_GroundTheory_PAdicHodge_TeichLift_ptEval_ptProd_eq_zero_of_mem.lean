-- Prove2me | Theorems.hex_3e.hex_a0.Thm_GroundTheory_PAdicHodge_TeichLift_ptEval_ptProd_eq_zero_of_mem
-- name    : GroundTheory.PAdicHodge.TeichLift.ptEval_ptProd_eq_zero_of_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:08:33.681534+00:00
-- url     : https://prove2.me/theorems/3ea04abd-cc07-5e08-a1ac-eb1edc70083c
-- title:
--   Teich Lift: pt Eval pt Prod eq zero of mem
-- statement:
--   The Teich Lift construction uses the pt Eval pt Prod eq zero of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/PtEvalPtProdEqZeroOfMem.lean#L241-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/PtEvalPtProdEqZeroOfMem.lean#L241-L245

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

theorem GroundTheory.PAdicHodge.TeichLift.ptEval_ptProd_eq_zero_of_mem {l : List T.Pt} {P : T.Pt} (hP : P ∈ l) (hr : T.ptRad P.1 ≤ ρ0) :
    T.ptEval P.2 hr (T.ptProd ρ0 l) = 0 := by sorry
