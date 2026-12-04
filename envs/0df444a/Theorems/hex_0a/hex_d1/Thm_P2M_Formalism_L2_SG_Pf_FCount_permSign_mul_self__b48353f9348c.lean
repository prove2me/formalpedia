-- Prove2me | Theorems.hex_0a.hex_d1.Thm_P2M_Formalism_L2_SG_Pf_FCount_permSign_mul_self__b48353f9348c
-- name    : P2M_Formalism_L2_SG_Pf_FCount_permSign_mul_self__b48353f9348c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:57:03.313547+00:00
-- url     : https://prove2.me/theorems/0ad1ecf1-7b31-54a3-bfbb-0ee545cfd0c7
-- title:
--   P2 M Formalism L2 SG Pf FCount perm Sign mul self  b48353f9348c: P2 M Formalism L2 SG Pf FCount perm Sign mul self  b48353f9348c
-- statement:
--   The P2 M Formalism L2 SG Pf FCount perm Sign mul self  b48353f9348c construction uses the P2 M Formalism L2 SG Pf FCount perm Sign mul self  b48353f9348c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FiberCountTh.lean#L175-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FiberCountTh.lean#L175-L180

import Definitions.hex_1c.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FiberCount
import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
import Definitions.hex_8d.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumGlue
import Definitions.hex_8e.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FiberCountTh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.PCount
open Classical ValuativeRel
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
  (δ : ∀ p : PlF D, (D.s.atP p).Fp)

theorem P2M_Formalism_L2_SG_Pf_FCount_permSign_mul_self__b48353f9348c (p : PlF D) : sgnP (D := D) p * sgnP p = 1 := by sorry

alias «Formalism».«L2».«SG».«Pf».«FCount».«permSign_mul_self₂» := P2M_Formalism_L2_SG_Pf_FCount_permSign_mul_self__b48353f9348c
