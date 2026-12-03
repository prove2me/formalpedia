-- Prove2me | Theorems.hex_0b.hex_07.Thm_GroundTheory_PAdicHodge_ExtRobba_exists_eq_gammaPi_mul
-- name    : GroundTheory.PAdicHodge.ExtRobba.exists_eq_gammaPi_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T20:22:00.441378+00:00
-- url     : https://prove2.me/theorems/0b077a0a-c4f1-4f62-b4ee-e658c812e728
-- title:
--   Ext Robba: exists eq gamma Pi mul
-- statement:
--   The Ext Robba construction uses the exists eq gamma Pi mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L308-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L308-L354

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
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
open GroundTheory.PAdicHodge.ExtRobba
open IsLocalRing WittVector Ideal TensorProduct
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [CharP L p] [PerfectRing L p]
variable (ι : ResidueField (normInteger K) →+* L)
variable {ϖ : normInteger K} (hϖ : Irreducible ϖ)
include hϖ
include hϖ

theorem GroundTheory.PAdicHodge.ExtRobba.exists_eq_gammaPi_mul {x : Gamma p ι} (hx : gammaRed p ι x = 0) :
    ∃ y, x = gammaPi p ι ϖ * y ∧
      ((∀ a, ‖ι a‖ ≤ 1) → x ∈ gammaInt p ι → y ∈ gammaInt p ι) := by sorry
