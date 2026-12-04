-- Prove2me | Theorems.hex_42.hex_15.Thm_period_ring_base_base_th_add
-- name    : period_ring_base.base_th_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T19:22:54.378871+00:00
-- url     : https://prove2.me/theorems/421575bd-1e13-5453-b5b0-9e315a86a70d
-- title:
--   period ring base: base th add
-- statement:
--   The period ring base construction uses the base th add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/BaseThetaVanishing/BaseThZero.lean#L104-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/BaseThetaVanishing/BaseThZero.lean#L104-L106

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_df.hex_e1.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_BaseThetaVanishing_BaseThZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
open Topology Filter
open BaseB
variable (l : ℕ) [Fact l.Prime]

theorem period_ring_base.base_th_add : ∀ x ∈ Plus l, ∀ y ∈ Plus l, th l (x + y) = th l x + th l y := by sorry
