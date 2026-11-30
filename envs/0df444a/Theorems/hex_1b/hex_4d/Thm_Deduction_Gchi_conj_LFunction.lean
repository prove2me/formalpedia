-- Prove2me | Theorems.hex_1b.hex_4d.Thm_Deduction_Gchi_conj_LFunction
-- name    : Deduction.Gchi_conj_LFunction
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T09:34:35.476793+00:00
-- url     : https://prove2.me/theorems/1b4ded79-9f29-4f45-a386-d2d3b6f8c826
-- title:
--   Deduction: Gchi conj LFunction
-- statement:
--   The Deduction construction uses the Gchi conj LFunction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/GchiConj.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/GchiConj.lean#L19-L26

import Definitions.hex_d9.hex_2f.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauZeroFreeCriterion
import Definitions.hex_a2.hex_21.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_LFunctionConj
import Definitions.hex_62.hex_80.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_GchiConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory Set Filter Topology
noncomputable section
open Deduction

theorem Deduction.Gchi_conj_LFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    DirichletCharacter.LFunction χ⁻¹ =
      (starRingEnd ℂ) ∘ DirichletCharacter.LFunction χ ∘ (starRingEnd ℂ) := by sorry
