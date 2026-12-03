-- Prove2me | Theorems.hex_3a.hex_3d.Thm_Formalism_IndefR_Conj_cc_mul_cc
-- name    : Formalism.IndefR.Conj.cc_mul_cc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:09:09.796359+00:00
-- url     : https://prove2.me/theorems/3a3d7c18-6b64-5043-91ab-e247a85f6df9
-- title:
--   Conj: cc mul cc
-- statement:
--   The Conj construction uses the cc mul cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ConjLemmas.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ConjLemmas.lean#L25-L26

import Definitions.hex_b2.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteReal_IsThPKernelSigBase
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ed.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjLemmas
import Theorems.hex_a7.hex_0f.Thm_Formalism_HC_Frame_cc_mul_cc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.FrobeniusOrbits
open Formalism Formalism.IndefR Formalism.IndefR.Conj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Conj.cc_mul_cc : D.R.cc * D.R.cc = 1 := by sorry
