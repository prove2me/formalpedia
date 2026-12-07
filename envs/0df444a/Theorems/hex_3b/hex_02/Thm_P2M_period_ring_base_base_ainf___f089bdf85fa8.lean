-- Prove2me | Theorems.hex_3b.hex_02.Thm_P2M_period_ring_base_base_ainf___f089bdf85fa8
-- name    : P2M_period_ring_base_base_ainf___f089bdf85fa8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:16:26.613863+00:00
-- url     : https://prove2.me/theorems/3b0291b4-0f42-5689-9dbc-74967eca0c56
-- title:
--   P2 M period ring base base ainf   f089bdf85fa8: P2 M period ring base base ainf   f089bdf85fa8
-- statement:
--   The P2 M period ring base base ainf   f089bdf85fa8 construction uses the P2 M period ring base base ainf   f089bdf85fa8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/AinfPlusInjectivity/BaseAinfPlus.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/AinfPlusInjectivity/BaseAinfPlus.lean#L10-L11

import Definitions.hex_6d.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_CoeffLMul
import Definitions.hex_39.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_BaseAinfPlus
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

theorem P2M_period_ring_base_base_ainf___f089bdf85fa8 (l : ℕ) [Fact l.Prime] : ∀ x ∈ Ainf' l, φ l x ∈ Ainf' l := by sorry

alias «period_ring_base».«base_ainf_φ» := P2M_period_ring_base_base_ainf___f089bdf85fa8
