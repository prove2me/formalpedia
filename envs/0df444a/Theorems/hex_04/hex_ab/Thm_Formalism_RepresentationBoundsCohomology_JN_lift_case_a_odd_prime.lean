-- Prove2me | Theorems.hex_04.hex_ab.Thm_Formalism_RepresentationBoundsCohomology_JN_lift_case_a_odd_prime
-- name    : Formalism.RepresentationBoundsCohomology.JN.lift_case_a_odd_prime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:07:40.027795+00:00
-- url     : https://prove2.me/theorems/04ab547c-92ea-5c48-8b10-5982d73fc1cb
-- title:
--   JN: lift case a odd prime
-- statement:
--   The JN construction uses the lift case a odd prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/HerrComplexProofs/LiftCaseAHerrSources.lean#L67-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/HerrComplexProofs/LiftCaseAHerrSources.lean#L67-L108

import Definitions.hex_f5.hex_cc.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_LiftCaseAHerrSources
import Definitions.hex_2f.hex_52.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_InvariantsShortExact
import Definitions.hex_18.hex_35.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_GammaSubOneInvariantsHolds
import Definitions.hex_57.hex_da.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_LiftCaseAHerrSources
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2

theorem Formalism.RepresentationBoundsCohomology.JN.lift_case_a_odd_prime : LiftCaseAOddPrime := by sorry
