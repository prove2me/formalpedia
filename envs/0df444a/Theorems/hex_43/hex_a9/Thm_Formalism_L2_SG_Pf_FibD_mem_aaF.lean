-- Prove2me | Theorems.hex_43.hex_a9.Thm_Formalism_L2_SG_Pf_FibD_mem_aaF
-- name    : Formalism.L2.SG.Pf.FibD.mem_aaF
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:11:12.587595+00:00
-- url     : https://prove2.me/theorems/43a9a861-f6ff-5c87-8fe2-6c000c3fbda9
-- title:
--   Fib D: mem aa F
-- statement:
--   The Fib D construction uses the mem aa F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DdPowConj.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DdPowConj.lean#L24-L33

import Mathlib
import Definitions.hex_d7.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NotDvdDiff
import Definitions.hex_42.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_EmbeddingIntegerAlgebraMap
import Definitions.hex_4e.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemXS
import Definitions.hex_d9.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DdPowConj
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibD
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.L2.SG.Pf.FibD.mem_aaF {c b : Fin (D.R.rS + 1)} (hcb : c < b) {x y : D.host.E} (hx : x ∈ FibQ.aaF D b)
    (hy : y ∈ Formalism.L2.SG.Pf.StabIntSh.ddPow D (b.val - c.val)) : x * y ∈ FibQ.aaF D c := by sorry
