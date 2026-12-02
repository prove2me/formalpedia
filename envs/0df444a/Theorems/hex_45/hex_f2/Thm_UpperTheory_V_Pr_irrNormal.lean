-- Prove2me | Theorems.hex_45.hex_f2.Thm_UpperTheory_V_Pr_irrNormal
-- name    : UpperTheory.V.Pr.irrNormal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:18:29.964148+00:00
-- url     : https://prove2.me/theorems/45f2ae83-6bac-513f-b46b-c46870dfa4b8
-- title:
--   Pr: irr Normal
-- statement:
--   The Pr construction uses the irr Normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/IrrNormal.lean#L62-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/IrrNormal.lean#L62-L179

import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Definitions.hex_27.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_CharPerm
import Definitions.hex_60.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_CliffPrime
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Definitions.hex_7a.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExtIntegral
import Definitions.hex_77.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IrrNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial UpperTheory.V.U3 UpperTheory.V.Alg

theorem UpperTheory.V.Pr.irrNormal :
    UpperTheory.V.Pr.IrrNormal := by sorry
