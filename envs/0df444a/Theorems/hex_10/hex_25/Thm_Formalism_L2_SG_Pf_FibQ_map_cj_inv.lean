-- Prove2me | Theorems.hex_10.hex_25.Thm_Formalism_L2_SG_Pf_FibQ_map_cj_inv
-- name    : Formalism.L2.SG.Pf.FibQ.map_cj_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:36:33.102665+00:00
-- url     : https://prove2.me/theorems/10257414-1c1b-53bd-bea9-e5f9067c1f98
-- title:
--   Fib Q: map cj inv
-- statement:
--   The Fib Q construction uses the map cj inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IntMTranspose.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IntMTranspose.lean#L73-L76

import Mathlib
import Definitions.hex_63.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MemROf
import Definitions.hex_2f.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IntMTranspose
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibQ
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups PI.PairValDefs PI.NRCW IsDedekindDomain
  Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (Z : LocDat D) (p : PlF D) (g : Formalism.MainNotions.S.Loc.SplitG (Z.M p).L)

theorem Formalism.L2.SG.Pf.FibQ.map_cj_inv (A : Formalism.L2.SG.LsDatumB.MatP D p) (hA : IsUnit A.det) : (A⁻¹).map (Z.M p).L.cj = (A.map (Z.M p).L.cj)⁻¹ := by sorry
