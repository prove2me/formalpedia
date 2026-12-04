-- Prove2me | Theorems.hex_15.hex_df.Thm_P2M_Formalism_L2_SG_Pf_FibD__Of_eq_513cffe7d420
-- name    : P2M_Formalism_L2_SG_Pf_FibD__Of_eq_513cffe7d420
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:48:56.744853+00:00
-- url     : https://prove2.me/theorems/15df4e58-4c57-572f-a2cc-d66f1a2a2a35
-- title:
--   P2 M Formalism L2 SG Pf Fib D  Of eq 513cffe7d420: P2 M Formalism L2 SG Pf Fib D  Of eq 513cffe7d420
-- statement:
--   The P2 M Formalism L2 SG Pf Fib D  Of eq 513cffe7d420 construction uses the P2 M Formalism L2 SG Pf Fib D  Of eq 513cffe7d420 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NegOnePowSq.lean#L19-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NegOnePowSq.lean#L19-L48

import Mathlib
import Definitions.hex_e3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_InvAlgCf
import Definitions.hex_e6.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NegOnePowSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
  Formalism.L2.SG.Pf.AtPt
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibD
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (p : PlF D)

theorem P2M_Formalism_L2_SG_Pf_FibD__Of_eq_513cffe7d420 (A B : Formalism.L2.SG.PairVal.MatR D) :
    Formalism.L2.SG.Pf.StabShape.ρOf Zd.δ Zd.M p A B =
      Formalism.L2.SG.LsDatumB.sgnP p * Formalism.L2.SG.Pf.TupGlob.locR Zd p A B * Formalism.L2.SG.LsDatumB.sgnP p := by sorry

alias «Formalism».«L2».«SG».«Pf».«FibD».«ρOf_eq» := P2M_Formalism_L2_SG_Pf_FibD__Of_eq_513cffe7d420
