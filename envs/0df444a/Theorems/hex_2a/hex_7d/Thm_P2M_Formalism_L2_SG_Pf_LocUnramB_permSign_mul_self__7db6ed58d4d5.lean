-- Prove2me | Theorems.hex_2a.hex_7d.Thm_P2M_Formalism_L2_SG_Pf_LocUnramB_permSign_mul_self__7db6ed58d4d5
-- name    : P2M_Formalism_L2_SG_Pf_LocUnramB_permSign_mul_self__7db6ed58d4d5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:57:20.591467+00:00
-- url     : https://prove2.me/theorems/2a7d376f-5490-5883-b5bd-29c4a511df5d
-- title:
--   P2 M Formalism L2 SG Pf Loc Unram B perm Sign mul self  7db6ed58d4d5: P2 M Formalism L2 SG Pf Loc Unram B perm Sign mul self  7db6ed58d4d5
-- statement:
--   The P2 M Formalism L2 SG Pf Loc Unram B perm Sign mul self  7db6ed58d4d5 construction uses the P2 M Formalism L2 SG Pf Loc Unram B perm Sign mul self  7db6ed58d4d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocUnramB.lean#L777-L783
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocUnramB.lean#L777-L783

import Mathlib
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_83.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBCut
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_0b.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocUnramB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocUnramB
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups MeasureTheory Formalism.L2.SG.Pf.AtPt
open Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.MainNotions.S.Lat
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
  {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}

theorem P2M_Formalism_L2_SG_Pf_LocUnramB_permSign_mul_self__7db6ed58d4d5 (p : PlF D) : LsDatumB.sgnP p * LsDatumB.sgnP p = 1 := by sorry

alias «Formalism».«L2».«SG».«Pf».«LocUnramB».«permSign_mul_self₂» := P2M_Formalism_L2_SG_Pf_LocUnramB_permSign_mul_self__7db6ed58d4d5
