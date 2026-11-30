-- Prove2me | Theorems.hex_3b.hex_e3.Thm_GlobalTheory_BadCount_coeff_one_real_of_idem
-- name    : GlobalTheory.BadCount.coeff_one_real_of_idem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:38:50.678026+00:00
-- url     : https://prove2.me/theorems/3be36fde-dd2c-5297-8dad-fe14f9c3d8a3
-- title:
--   Bad Count: coeff one real of idem
-- statement:
--   The Bad Count construction uses the coeff one real of idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffOneRealOfIdem.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffOneRealOfIdem.lean#L38-L45

import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeMulLeftIdempotentGroupAlgebra
import Definitions.hex_ec.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriSubOnePow
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffOneRealOfIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
noncomputable section
open GlobalTheory GlobalTheory.BadCount

theorem GlobalTheory.BadCount.coeff_one_real_of_idem {H : Type} [Group H] [Finite H] (a : MonoidAlgebra ℂ H) (ha : a * a = a) :
    (((a.coeff 1).re : ℝ) : ℂ) = a.coeff 1 := by sorry
