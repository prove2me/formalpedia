-- Prove2me | Theorems.hex_0f.hex_d5.Thm_P2M_Formalism_L2_mrayRay_of_tied__e83a3638f428
-- name    : P2M_Formalism_L2_mrayRay_of_tied__e83a3638f428
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:57:28.999178+00:00
-- url     : https://prove2.me/theorems/0fd590f7-a6a5-4138-b978-2bb28d77d46b
-- title:
--   P2 M Formalism L2 mray Ray of tied  e83a3638f428: P2 M Formalism L2 mray Ray of tied  e83a3638f428
-- statement:
--   The P2 M Formalism L2 mray Ray of tied  e83a3638f428 construction uses the P2 M Formalism L2 mray Ray of tied  e83a3638f428 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/GlobalDatumRegularityOfTypesCompatibility.lean#L201-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/GlobalDatumRegularityOfTypesCompatibility.lean#L201-L203

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_8d.hex_37.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_IrreducibilityOfTheoremThree
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_5e.hex_5a.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsLabWD
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_b3.hex_b7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_GlobalDatumRegularityOfTypesCompatibility
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.N NumberField Polynomial
open Formalism Formalism.L2
open Formalism.L2.NT Formalism.L2.Host
variable (D : D7)
variable {D}
variable {jE : D.host.E →+* Qb}

theorem P2M_Formalism_L2_mrayRay_of_tied__e83a3638f428 (T : NormalizedTypesCompatibility D jE) (hC : NT.RayCFTImQ) (a : ℕ) (ha : 1 ≤ a) :
    Formalism.MainNotions.ArithmeticCylinders.MrayRay D a := by sorry

alias «Formalism».«L2».«mrayRay_of_tied'» := P2M_Formalism_L2_mrayRay_of_tied__e83a3638f428
