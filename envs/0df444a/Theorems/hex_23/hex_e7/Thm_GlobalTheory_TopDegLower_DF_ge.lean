-- Prove2me | Theorems.hex_23.hex_e7.Thm_GlobalTheory_TopDegLower_DF_ge
-- name    : GlobalTheory.TopDegLower.DF_ge
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:46:31.498835+00:00
-- url     : https://prove2.me/theorems/23e7591a-4d96-5ed2-a417-76d80432d44e
-- title:
--   Top Deg Lower: DF ge
-- statement:
--   The Top Deg Lower construction uses the DF ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoPiMulWeightLengthLeMaxWeightDegreeSq.lean#L37-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoPiMulWeightLengthLeMaxWeightDegreeSq.lean#L37-L47

import Mathlib
import Definitions.hex_a6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThreeLeScaleOfPowBound
import Definitions.hex_fc.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_OrientationExclusive
import Definitions.hex_0b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPageRunRecord
import Definitions.hex_24.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoPiMulWeightLengthLeMaxWeightDegreeSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj
open GlobalTheory GlobalTheory.TopDegLower
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L}

theorem GlobalTheory.TopDegLower.DF_ge (Tp : ParamsT D L P) (hK : DV.KapDef D) {j : ℕ} (hj : InR D j) (τ : D.what₂.Tau) :
    Tp.TO ≤ WeightAlgebra.DF (lR Tp hK j) + 1 := by sorry
