-- Prove2me | Theorems.hex_37.hex_5f.Thm_P2M_GlobalTheory_LKCx_ClsReg_conj_rel_alg__3c2aef558ad4
-- name    : P2M_GlobalTheory_LKCx_ClsReg_conj_rel_alg__3c2aef558ad4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:06:48.52846+00:00
-- url     : https://prove2.me/theorems/375fa56e-fe36-4a88-85a8-7d7e4d56652c
-- title:
--   P2 M Global Theory LKCx Cls Reg conj rel alg  3c2aef558ad4: P2 M Global Theory LKCx Cls Reg conj rel alg  3c2aef558ad4
-- statement:
--   The P2 M Global Theory LKCx Cls Reg conj rel alg  3c2aef558ad4 construction uses the P2 M Global Theory LKCx Cls Reg conj rel alg  3c2aef558ad4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitsConjOfMinpolyEqOfSeparable.lean#L15-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitsConjOfMinpolyEqOfSeparable.lean#L15-L33

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_ee.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePairsSameSimilitude
import Definitions.hex_00.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateTwistedUnitCommutes
import Definitions.hex_0d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjugatesAlgebraRelation
import Definitions.hex_d9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsUnitMemOfSpanBaseChange
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyLeBaseChange
import Definitions.hex_9d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsConjOfMinpolyEqOfSeparable
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKCx GlobalTheory.LKCx.ClsReg

theorem P2M_GlobalTheory_LKCx_ClsReg_conj_rel_alg__3c2aef558ad4 {p : ℕ} [Fact p.Prime] (G : HTGroup p) (β e e' : G.Cˣ) (a' : G.C) (r r' : ℚˣ) :
    algebraMap ℚ G.C (r : ℚ) * ((e : G.C) * a' * ((β : G.C) * sh G (e : G.C) * ((β⁻¹ : G.Cˣ) : G.C))) =
      algebraMap ℚ G.C ((r : ℚ) / r') * (((e * e'⁻¹ : G.Cˣ) : G.C) * (algebraMap ℚ G.C (r' : ℚ) *
        ((e' : G.C) * a' * ((β : G.C) * sh G (e' : G.C) * ((β⁻¹ : G.Cˣ) : G.C)))) *
        ((β : G.C) * sh G ((e * e'⁻¹ : G.Cˣ) : G.C) * ((β⁻¹ : G.Cˣ) : G.C))) := by sorry

alias «GlobalTheory».«LKCx».«ClsReg».«conj_rel_alg'» := P2M_GlobalTheory_LKCx_ClsReg_conj_rel_alg__3c2aef558ad4
