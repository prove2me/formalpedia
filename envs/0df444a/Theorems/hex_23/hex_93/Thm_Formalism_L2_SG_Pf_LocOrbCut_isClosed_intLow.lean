-- Prove2me | Theorems.hex_23.hex_93.Thm_Formalism_L2_SG_Pf_LocOrbCut_isClosed_intLow
-- name    : Formalism.L2.SG.Pf.LocOrbCut.isClosed_intLow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:18:24.379478+00:00
-- url     : https://prove2.me/theorems/23939c0a-b3ed-58b7-9517-8fc40c1e0ee4
-- title:
--   Loc Orb Cut: is Closed int Low
-- statement:
--   The Loc Orb Cut construction uses the is Closed int Low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbCut.lean#L349-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbCut.lean#L349-L365

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbCut
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.LocOrbSumPf
open Classical ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]

theorem Formalism.L2.SG.Pf.LocOrbCut.isClosed_intLow [T2Space E] (M : Loc.Model F E) (hRcl : IsClosed (M.R : Set E)) {n : ℕ} :
    IsClosed {l : Matrix (Fin n) (Fin n) E | Formalism.MainNotions.S.TieN.IntLow M l} := by sorry
