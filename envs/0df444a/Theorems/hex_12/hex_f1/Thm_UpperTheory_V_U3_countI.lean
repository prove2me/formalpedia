-- Prove2me | Theorems.hex_12.hex_f1.Thm_UpperTheory_V_U3_countI
-- name    : UpperTheory.V.U3.countI
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:18:47.872366+00:00
-- url     : https://prove2.me/theorems/12f17a51-9f7b-5665-a429-5985b627d612
-- title:
--   U3: count I
-- statement:
--   The U3 construction uses the count I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/CountI.lean#L22-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/CountI.lean#L22-L136

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_03.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_GdOfHost
import Definitions.hex_aa.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_OrbFacts
import Definitions.hex_79.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_OrbSum
import Definitions.hex_ea.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_SplittingFieldIsoQuadratic
import Definitions.hex_1e.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostIndex
import Definitions.hex_80.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_primesex
import Definitions.hex_17.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_CountI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.GalOfCusp Matrix IsLocalRing
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3

theorem UpperTheory.V.U3.countI :
    CorGK → CountI := by sorry
