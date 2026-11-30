-- Prove2me | Theorems.hex_1c.hex_cc.Thm_FourierJacobi_Algebra_heightExpansion1
-- name    : FourierJacobi.Algebra.heightExpansion1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T09:56:40.061314+00:00
-- url     : https://prove2.me/theorems/1cccfbe2-e555-45c3-95bb-ab6d00a16bf2
-- title:
--   Algebra: height Expansion1
-- statement:
--   The Algebra construction uses the height Expansion1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Algebra/WeylData.lean#L169-L174
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Algebra/WeylData.lean#L169-L174

import Definitions.hex_ee.hex_35.Def_FourierJacobi_Algebra_RegionSum
import Definitions.hex_a7.hex_74.Def_FourierJacobi_Algebra_EulerFactors
import Definitions.hex_00.hex_80.Def_FourierJacobi_Algebra_WeylData
set_option autoImplicit false
open FourierJacobi
open FourierJacobi.Algebra
variable {K : Type*} [Field K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem FourierJacobi.Algebra.heightExpansion1 (t a b d : K) :
    weylHeight1 t a b d = evalCoefficients d (whCoeffs1 t a b) := by sorry
