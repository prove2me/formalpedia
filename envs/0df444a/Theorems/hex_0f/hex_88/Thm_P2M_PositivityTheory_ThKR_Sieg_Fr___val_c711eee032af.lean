-- Prove2me | Theorems.hex_0f.hex_88.Thm_P2M_PositivityTheory_ThKR_Sieg_Fr___val_c711eee032af
-- name    : P2M_PositivityTheory_ThKR_Sieg_Fr___val_c711eee032af
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:39:04.113444+00:00
-- url     : https://prove2.me/theorems/0f88d073-2c50-5a05-87c3-9781d6f5892a
-- title:
--   P2 M Positivity Theory Th KR Sieg Fr   val c711eee032af: P2 M Positivity Theory Th KR Sieg Fr   val c711eee032af
-- statement:
--   The P2 M Positivity Theory Th KR Sieg Fr   val c711eee032af construction uses the P2 M Positivity Theory Th KR Sieg Fr   val c711eee032af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelMod.lean#L169-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelMod.lean#L169-L170

import Definitions.hex_60.hex_18.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelHaar
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_3a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharEqOfIsOpenEmbeddingRestrictStatement
import Definitions.hex_32.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharProdCongrStatement
import Definitions.hex_4b.hex_37.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory MeasureTheory.Measure Topology Set Matrix
open Formalism.UG (cT cT_mul cT_one)
open scoped NNReal ENNReal Pointwise
open PositivityTheory PositivityTheory.ThKR PositivityTheory.ThKR.Sieg
variable {R : Type} [CommRing R] {s : R →+* R} {n k : ℕ} {J : Matrix (Fin n) (Fin n) R} {X Y : Matrix (Fin n) (Fin k) R}
variable [Invertible (2 : R)]

theorem P2M_PositivityTheory_ThKR_Sieg_Fr___val_c711eee032af (h : Fr s J X Y) (Z₀ Z : W1 s J X Y) :
    (h.β Z₀ Z).1 = (⅟2 : R) • (cT s Z.1 * J * Z₀.1 - cT s Z₀.1 * J * Z.1) := by sorry

alias «PositivityTheory».«ThKR».«Sieg».«Fr».«β_val» := P2M_PositivityTheory_ThKR_Sieg_Fr___val_c711eee032af
