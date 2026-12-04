-- Prove2me | Theorems.hex_27.hex_36.Thm_Formalism_L2_G_ServJointF_ColBr_toF_tied
-- name    : Formalism.L2.G.ServJointF.ColBr.toF_tied
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:49:12.121714+00:00
-- url     : https://prove2.me/theorems/27365f87-c194-5330-baca-de57ac9487fa
-- title:
--   Col Br: to F tied
-- statement:
--   The Col Br construction uses the to F tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ServJointF.lean#L114-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ServJointF.lean#L114-L125

import Definitions.hex_e5.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ValIntNonneg
import Definitions.hex_fb.hex_f6.Def_Formalism_LocalToGlobal_GroupLattices_ServJointF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.L2.DIV Formalism.L2.Indef
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.ServJointF
open Formalism.L2.G.ServJoint

theorem Formalism.L2.G.ServJointF.ColBr.toF_tied {D : D7} {B : ColBr D} (hB : B.Tied) : (ColBr.toF B).Tied := by sorry
