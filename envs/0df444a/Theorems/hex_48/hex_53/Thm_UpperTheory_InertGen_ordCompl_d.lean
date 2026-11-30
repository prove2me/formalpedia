-- Prove2me | Theorems.hex_48.hex_53.Thm_UpperTheory_InertGen_ordCompl_d
-- name    : UpperTheory.InertGen.ordCompl_d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:23:42.41814+00:00
-- url     : https://prove2.me/theorems/485369fd-049c-5720-8eae-e634a9e87c7a
-- title:
--   Inert Gen: ord Compl d
-- statement:
--   The Inert Gen construction uses the ord Compl d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/InertGen.lean#L180-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/InertGen.lean#L180-L183

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_e6.hex_f6.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_CycBasic
import Definitions.hex_c1.hex_62.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_InertGen
import Theorems.hex_d9.hex_32.Thm_Formalism_HC_D7_ordCompl_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
open UpperTheory UpperTheory.InertGen
open Formalism.HC Formalism.FrobeniusOrbits Formalism.BasicNotions
variable {R : Ranks} (H : Host R)

theorem UpperTheory.InertGen.ordCompl_d : ordCompl[H.d] H.condN = H.QS * H.q := by sorry
