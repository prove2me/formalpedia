-- Prove2me | Theorems.hex_3e.hex_46.Thm_Formalism_L2_SG_Pf_Cnt_R3_prim0
-- name    : Formalism.L2.SG.Pf.Cnt.R3.prim0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:01:46.831519+00:00
-- url     : https://prove2.me/theorems/3e46df5d-d4fa-5610-a5b1-0e3cf65e2a00
-- title:
--   R3: prim0
-- statement:
--   The R3 construction uses the prim0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/CoeffOfSpan.lean#L206-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/CoeffOfSpan.lean#L206-L231

import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Definitions.hex_34.hex_77.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CoeffOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {T T' : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {F' : LFlag (VS D) D.R.rS T'}
variable (hw : LinearIndependent D.host.E (Sum.elim F0.fvec F'.fl.fvec))
include hw
variable {Λ : Submodule (𝓞 D.host.E) (VS D).V}
  (hB : Λ ⊓ (UPair D F0 F').restrictScalars (𝓞 D.host.E) = BB D F0 F')
include hB

theorem Formalism.L2.SG.Pf.Cnt.R3.prim0 (c : D.host.E) (hc : c • F0.z ∈ Lsub Λ (lf D F0)) : ∃ o : 𝓞 D.host.E, (o : D.host.E) = c := by sorry
