-- Prove2me | Theorems.hex_0f.hex_d4.Thm_Formalism_MainNotions_flipOneThree_Pf_kF_mem
-- name    : Formalism.MainNotions.flipOneThree.Pf.kF_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:00:41.346459+00:00
-- url     : https://prove2.me/theorems/0fd4d98a-044d-5ed4-baf5-9997c7f80e02
-- title:
--   Pf: k F mem
-- statement:
--   The Pf construction uses the k F mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LatticeCountPrimeMonoLevel.lean#L115-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LatticeCountPrimeMonoLevel.lean#L115-L119

import Definitions.hex_e4.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundLargeConductor
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.kF_mem (X : Dat) (K : Cst) (R : RS X.p X.n') (al be : X.TT → ℕ) :
    RhoL R (flatW X.m al be) (X.tStar K al be) X.c4 (X.D1 K)
      ((1 - X.kF K R al be) * dL R (flatW X.m al be)) := by sorry
