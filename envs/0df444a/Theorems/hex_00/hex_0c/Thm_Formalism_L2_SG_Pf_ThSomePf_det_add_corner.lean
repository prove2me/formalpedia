-- Prove2me | Theorems.hex_00.hex_0c.Thm_Formalism_L2_SG_Pf_ThSomePf_det_add_corner
-- name    : Formalism.L2.SG.Pf.ThSomePf.det_add_corner
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:02:57.29429+00:00
-- url     : https://prove2.me/theorems/000cb020-37be-5a60-9c46-45d903dbd90b
-- title:
--   Th Some Pf: det add corner
-- statement:
--   The Th Some Pf construction uses the det add corner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThSomePf.lean#L48-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThSomePf.lean#L48-L64

import Mathlib
import Definitions.hex_0b.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocUnramB
import Definitions.hex_fd.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ScalKindPf
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_d4.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThSomePf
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ThSomePf
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.LocUnramB
open Formalism.L2.SG.LsDatumB
open scoped Matrix
variable {K : Type} [Field K] {r : ℕ}

theorem Formalism.L2.SG.Pf.ThSomePf.det_add_corner (A : Matrix (Fin (r + 1)) (Fin (r + 1)) K) (c : K) :
    (A + Matrix.of fun a b => if a = Fin.last r ∧ b = Fin.last r then c else 0).det =
      A.det + c * (A.submatrix Fin.castSucc Fin.castSucc).det := by sorry
