-- Prove2me | Theorems.hex_26.hex_6a.Thm_GlobalTheory_NormSum_Expand_closeTo_div
-- name    : GlobalTheory.NormSum.Expand.closeTo_div
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:03:45.34598+00:00
-- url     : https://prove2.me/theorems/266ab087-e9cf-5afd-aca3-af88fcc579f2
-- title:
--   Expand: close To div
-- statement:
--   The Expand construction uses the close To div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DefiniteThetaPairTestVectorExpansion.lean#L205-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DefiniteThetaPairTestVectorExpansion.lean#L205-L217

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_2f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPointStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_43.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOneStatement
import Definitions.hex_64.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTestVectorExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Expand
variable {D : D7}

theorem GlobalTheory.NormSum.Expand.closeTo_div {cc : Ideal (𝓞 D.host.K)} {N N' m Q : ℕ} (hQ : 0 < Q) {g : GL (Fin N) (AE D)}
    {g' : GL (Fin N') (AE D)}
    {z z' : Matrix (Fin N') (Fin N) D.host.E} (h : CloseTo D cc (m * Q) g g' z z') :
    CloseTo D cc m g g' ((Q : D.host.E)⁻¹ • z) ((Q : D.host.E)⁻¹ • z') := by sorry
