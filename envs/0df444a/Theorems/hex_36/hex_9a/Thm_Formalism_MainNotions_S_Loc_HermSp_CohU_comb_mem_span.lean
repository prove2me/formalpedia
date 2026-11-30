-- Prove2me | Theorems.hex_36.hex_9a.Thm_Formalism_MainNotions_S_Loc_HermSp_CohU_comb_mem_span
-- name    : Formalism.MainNotions.S.Loc.HermSp.CohU.comb_mem_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:51:57.785176+00:00
-- url     : https://prove2.me/theorems/369a4266-feb4-4585-a77b-c81927832aee
-- title:
--   Coh U: comb mem span
-- statement:
--   The Coh U construction uses the comb mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarCohPfA.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarCohPfA.lean#L82-L84

import Mathlib
import Definitions.hex_e4.hex_bc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LinQRawRange
import Definitions.hex_f6.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarCohPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.Loc.HermSp Formalism.MainNotions.S.Loc.HermSp.CohU
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {H}

theorem Formalism.MainNotions.S.Loc.HermSp.CohU.comb_mem_span {ι : Type} [Fintype ι] (v : ι → V) (c : ι → E) :
    ∑ j, c j • v j ∈ Submodule.span E (Set.range v) := by sorry
