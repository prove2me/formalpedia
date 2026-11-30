-- Prove2me | Theorems.hex_32.hex_4e.Thm_Formalism_L2_SG_SupportG_not_posSemidef_ones_sub_one_fin_two
-- name    : Formalism.L2.SG.SupportG.not_posSemidef_ones_sub_one_fin_two
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:45:17.151142+00:00
-- url     : https://prove2.me/theorems/324e21aa-afc4-59e4-8129-2d50dd7cedee
-- title:
--   Support G: not pos Semidef ones sub one fin two
-- statement:
--   The Support G construction uses the not pos Semidef ones sub one fin two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/SupportG.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/SupportG.lean#L50-L56

import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.SupportG
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.SupportG.not_posSemidef_ones_sub_one_fin_two :
    ¬ (Matrix.of fun x y : Fin 2 => (1 : ℂ) - (1 : ℂ) * (if x = y then 1 else 0)).PosSemidef := by sorry
