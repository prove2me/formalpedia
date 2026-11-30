-- Prove2me | Theorems.hex_17.hex_b8.Thm_Formalism_MainNotions_ShortIntervalPrimes_log_height_family_of_part_five
-- name    : Formalism.MainNotions.ShortIntervalPrimes.log_height_family_of_part_five
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:10:19.835596+00:00
-- url     : https://prove2.me/theorems/17b86ad8-d7a6-5fbf-88a1-49e659e723ae
-- title:
--   Short Interval Primes: log height family of part five
-- statement:
--   The Short Interval Primes construction uses the log height family of part five property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1160-L1161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1160-L1161

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.ShortIntervalPrimes.log_height_family_of_part_five {eps : ℝ} (Fm : FamP eps) (h : StandardLattice.PartFiveFamilyBounds Fm) : ShortIntervalPrimes.proportionalityInputFamily Fm := by sorry
