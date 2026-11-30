-- Prove2me | Theorems.hex_39.hex_99.Thm_P2M_Formalism_MainNotions_GlobalTheoryTheory_jnt_nums__c9784620d16b
-- name    : P2M_Formalism_MainNotions_GlobalTheoryTheory_jnt_nums__c9784620d16b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:02:59.554062+00:00
-- url     : https://prove2.me/theorems/39999722-c400-56d0-8b52-f0240d603abc
-- title:
--   P2 M Formalism Main Notions Global Theory Theory jnt nums  c9784620d16b: P2 M Formalism Main Notions Global Theory Theory jnt nums  c9784620d16b
-- statement:
--   The P2 M Formalism Main Notions Global Theory Theory jnt nums  c9784620d16b construction uses the P2 M Formalism Main Notions Global Theory Theory jnt nums  c9784620d16b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/Joints.lean#L559-L577
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/Joints.lean#L559-L577

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_99.hex_61.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_RamDiscr
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open scoped Pointwise

theorem P2M_Formalism_MainNotions_GlobalTheoryTheory_jnt_nums__c9784620d16b (D : D7) (T g1 g2 : ℕ) (Cn x b Lr b' Sc eta : ℝ)
    (h : Formalism.MainNotions.flipTwoThree.Nums D T g1 g2 Cn x b Lr b' Sc eta) :
    Real.log 2 ≤ Lr ∧ Real.log x ≤ Lr ∧ Real.log D.host.v ≤ Lr ∧
      |Formalism.MainNotions.TaylorLogMetric.logDerivativeAtOne D| ≤ Cn * Lr ∧ 1 ≤ D.host.v := by sorry

alias «Formalism».«MainNotions».«GlobalTheoryTheory».«jnt_nums'» := P2M_Formalism_MainNotions_GlobalTheoryTheory_jnt_nums__c9784620d16b
