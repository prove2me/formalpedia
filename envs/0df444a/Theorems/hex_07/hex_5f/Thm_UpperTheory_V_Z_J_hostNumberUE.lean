-- Prove2me | Theorems.hex_07.hex_5f.Thm_UpperTheory_V_Z_J_hostNumberUE
-- name    : UpperTheory.V.Z.J.hostNumberUE
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T18:47:40.967725+00:00
-- url     : https://prove2.me/theorems/075f4331-1214-59c3-9364-80ef909a1c2f
-- title:
--   J: host Number UE
-- statement:
--   The J construction uses the host Number UE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/LogarithmicNormBounds/HostNumberU.lean#L330-L376
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/LogarithmicNormBounds/HostNumberU.lean#L330-L376

import Definitions.hex_a5.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_LogarithmicNormBounds_HostUnl
import Definitions.hex_92.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_Number
import Definitions.hex_89.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_LogarithmicNormBounds_HostNumberU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
attribute [-instance] UpperTheory.V.Pr.IsCD.toIsDomain UpperTheory.V.Pr.IsCD.toIsDiscreteValuationRing
open NumberField Matrix IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Aut UpperTheory.V.UnitaryThreeInertia
open IsDedekindDomain
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.HV GlobalTheory.GalOfCusp UpperTheory.V.Th UpperTheory.V.Z.J

theorem UpperTheory.V.Z.J.hostNumberUE :
    Af.HypothesesH → UnlEndLogNorm → CongruenceNumberUnitaryThree → UnitaryThreeInertia.HostNumber := by sorry
