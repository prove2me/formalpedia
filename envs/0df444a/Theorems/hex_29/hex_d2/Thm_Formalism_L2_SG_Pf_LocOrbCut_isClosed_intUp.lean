-- Prove2me | Theorems.hex_29.hex_d2.Thm_Formalism_L2_SG_Pf_LocOrbCut_isClosed_intUp
-- name    : Formalism.L2.SG.Pf.LocOrbCut.isClosed_intUp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:18:43.147351+00:00
-- url     : https://prove2.me/theorems/29d26f4c-6dea-5526-a6fd-15f6ba86cb7f
-- title:
--   Loc Orb Cut: is Closed int Up
-- statement:
--   The Loc Orb Cut construction uses the is Closed int Up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbCut.lean#L367-L383
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbCut.lean#L367-L383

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

theorem Formalism.L2.SG.Pf.LocOrbCut.isClosed_intUp [T2Space E] (M : Loc.Model F E) (hRcl : IsClosed (M.R : Set E)) {n : ℕ} :
    IsClosed {l : Matrix (Fin n) (Fin n) E | Formalism.MainNotions.S.TieN.IntUp M l} := by sorry
