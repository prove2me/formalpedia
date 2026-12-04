-- Prove2me | Theorems.hex_10.hex_7c.Thm_Formalism_L2_SG_Pf_PCount_zzPlus_second_projection
-- name    : Formalism.L2.SG.Pf.PCount.zzPlus_second_projection
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:37:05.697115+00:00
-- url     : https://prove2.me/theorems/107c03fb-c27a-52e2-8dba-60e0cf5b5f23
-- title:
--   PCount: zz Plus second projection
-- statement:
--   The PCount construction uses the zz Plus second projection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ZzPlusSecondProjection.lean#L209-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ZzPlusSecondProjection.lean#L209-L216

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
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E} {r : ℕ}

theorem Formalism.L2.SG.Pf.PCount.zzPlus_second_projection {g : Loc.SplitG M.L} (hM : M.split = some g) (Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (T T' : F) :
    (Loc.HermSp.ZZplusOf M Zh T T').map (p2 g.e) =
      -((g.q : F)⁻¹ • (Zh.map (p2 g.e)).transpose) -
        (T' / (g.q : F)) • (Ecorner r : Matrix (Fin (r + 1)) (Fin (r + 1)) F) := by sorry
