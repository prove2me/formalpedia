-- Prove2me | Theorems.hex_23.hex_e9.Thm_period_ring_base_BaseC_coeff_l_mul
-- name    : period_ring_base.BaseC.coeff_l_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:13:11.865627+00:00
-- url     : https://prove2.me/theorems/23e92db2-50f3-50eb-9f82-5d262a670d10
-- title:
--   Base C: coeff l mul
-- statement:
--   The Base C construction uses the coeff l mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/AinfPlusInjectivity/CoeffLMul.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/AinfPlusInjectivity/CoeffLMul.lean#L61-L64

import Definitions.hex_33.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_ABInjective
import Definitions.hex_6d.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_CoeffLMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
open period_ring_base.BaseC
variable {l : ℕ} [Fact l.Prime]

theorem period_ring_base.BaseC.coeff_l_mul {n : ℕ} (hn : n ≠ 0) (b : AInf ℂ_[l] l) : ((l : AInf ℂ_[l] l) ^ n * b).coeff 0 = 0 := by sorry
