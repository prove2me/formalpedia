-- Prove2me | Theorems.hex_2c.hex_98.Thm_P2M_Formalism_L2_SG_Pf_PCount_permSign_mul_self__38c49d9f77cd
-- name    : P2M_Formalism_L2_SG_Pf_PCount_permSign_mul_self__38c49d9f77cd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:44:09.58454+00:00
-- url     : https://prove2.me/theorems/2c98c966-ee0b-503e-b024-48a9d5585514
-- title:
--   P2 M Formalism L2 SG Pf PCount perm Sign mul self  38c49d9f77cd: P2 M Formalism L2 SG Pf PCount perm Sign mul self  38c49d9f77cd
-- statement:
--   The P2 M Formalism L2 SG Pf PCount perm Sign mul self  38c49d9f77cd construction uses the P2 M Formalism L2 SG Pf PCount perm Sign mul self  38c49d9f77cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ZzPlusSecondProjection.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ZzPlusSecondProjection.lean#L67-L72

import Definitions.hex_38.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountP
import Definitions.hex_3c.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcIntGen
import Definitions.hex_79.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZzPlusSecondProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}

theorem P2M_Formalism_L2_SG_Pf_PCount_permSign_mul_self__38c49d9f77cd (p : PlF D) : LsDatumB.sgnP p * LsDatumB.sgnP p = (1 : MatP D p) := by sorry

alias «Formalism».«L2».«SG».«Pf».«PCount».«permSign_mul_self₂» := P2M_Formalism_L2_SG_Pf_PCount_permSign_mul_self__38c49d9f77cd
