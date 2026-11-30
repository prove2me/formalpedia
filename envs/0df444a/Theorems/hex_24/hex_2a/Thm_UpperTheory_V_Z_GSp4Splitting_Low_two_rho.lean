-- Prove2me | Theorems.hex_24.hex_2a.Thm_UpperTheory_V_Z_GSp4Splitting_Low_two_rho
-- name    : UpperTheory.V.Z.GSp4Splitting.Low.two_rho
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:28:12.446218+00:00
-- url     : https://prove2.me/theorems/242a9466-d6d4-5dc3-81e3-589881f5ed3c
-- title:
--   Low: two rho
-- statement:
--   The Low construction uses the two rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/LowTypeA.lean#L95-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/LowTypeA.lean#L95-L115

import Definitions.hex_f7.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ConeWeightsNotSecondType
import Definitions.hex_f3.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_LiftCommEAt
import Definitions.hex_bd.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LowTypeA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PositivityTheory.RgBcC.RealD PositivityTheory.Rg.Cz
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.GSp4Splitting UpperTheory.V.Z.GSp4Splitting.Low
variable {n : ℕ}

theorem UpperTheory.V.Z.GSp4Splitting.Low.two_rho : (fun a : Fin n => ((n : ℝ) - 1) - 2 * (a : ℕ)) =
    ∑ x : Fin n × Fin n, if x.1 < x.2 then ev x.1 - ev x.2 else 0 := by sorry
