-- Prove2me | Theorems.hex_45.hex_ef.Thm_P2M_period_ring_base_base_plus___20da6db90534
-- name    : P2M_period_ring_base_base_plus___20da6db90534
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:22:57.894968+00:00
-- url     : https://prove2.me/theorems/45ef3a6a-59bd-5058-b0cd-12ae84a7e103
-- title:
--   P2 M period ring base base plus   20da6db90534: P2 M period ring base base plus   20da6db90534
-- statement:
--   The P2 M period ring base base plus   20da6db90534 construction uses the P2 M period ring base base plus   20da6db90534 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/BaseThetaVanishing/BaseThZero.lean#L95-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/BaseThetaVanishing/BaseThZero.lean#L95-L97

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

theorem P2M_period_ring_base_base_plus___20da6db90534 : ∀ (g : GQ l) x, x ∈ Plus l → σD g x ∈ Plus l := by sorry

alias «period_ring_base».«base_plus_σ» := P2M_period_ring_base_base_plus___20da6db90534
