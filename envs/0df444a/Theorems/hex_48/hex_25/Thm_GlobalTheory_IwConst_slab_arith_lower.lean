-- Prove2me | Theorems.hex_48.hex_25.Thm_GlobalTheory_IwConst_slab_arith_lower
-- name    : GlobalTheory.IwConst.slab_arith_lower
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:28:21.358833+00:00
-- url     : https://prove2.me/theorems/48250a50-121f-55d2-8729-9b6e26a9e2c7
-- title:
--   Iw Const: slab arith lower
-- statement:
--   The Iw Const construction uses the slab arith lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaSlabSqueezedBetweenBalls.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaSlabSqueezedBetweenBalls.lean#L9-L21

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_05.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutOutSubgroupTangentSecondOrderHilbertSchmidtStatement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaSlabSqueezedBetweenBalls
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
open GlobalTheory GlobalTheory.IwConst

theorem GlobalTheory.IwConst.slab_arith_lower {a s r t η u v : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hst : s < t) (hrt : r < t)
    (ht : t ≤ 1 / 24) (hη : 0 < η) (htη : 3 * t * (1 + η) ≤ η) (h1 : a < 1 / 8 + s + a * s)
    (h2 : a ≤ u + a ^ 2) (h3 : u ≤ v + a * s) (h4 : v ≤ r) : a ≤ (1 + η) * r := by sorry
