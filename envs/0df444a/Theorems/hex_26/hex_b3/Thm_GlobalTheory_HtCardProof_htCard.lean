-- Prove2me | Theorems.hex_26.hex_b3.Thm_GlobalTheory_HtCardProof_htCard
-- name    : GlobalTheory.HtCardProof.htCard
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:40:21.678997+00:00
-- url     : https://prove2.me/theorems/26b338fb-a2bd-5958-aafb-7b510184f402
-- title:
--   Ht Card Proof: ht Card
-- statement:
--   The Ht Card Proof construction uses the ht Card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCount.lean#L70-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCount.lean#L70-L70

import Mathlib
import Definitions.hex_d1.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HtCard_dc8d0288cd3c1f6b
import Definitions.hex_a0.hex_40.Def_Development_AutomorphicArithmetic_BlochKatoExtensions_PhtCmp
import Definitions.hex_fe.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVOfNotJump
import Definitions.hex_fc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactGroupRepDefinedOverFiniteExtension
import Definitions.hex_39.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsContinuousLadicGalRepModelFiniteExtHost
import Definitions.hex_3a.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocA
import Definitions.hex_eb.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HtCardProof
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.L2 Module

theorem GlobalTheory.HtCardProof.htCard : GlobalTheory.HeightCounting.HtCard := by sorry
