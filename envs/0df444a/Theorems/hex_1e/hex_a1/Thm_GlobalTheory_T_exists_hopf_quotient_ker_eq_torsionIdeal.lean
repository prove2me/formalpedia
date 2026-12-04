-- Prove2me | Theorems.hex_1e.hex_a1.Thm_GlobalTheory_T_exists_hopf_quotient_ker_eq_torsionIdeal
-- name    : GlobalTheory.T.exists_hopf_quotient_ker_eq_torsionIdeal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:30:39.814206+00:00
-- url     : https://prove2.me/theorems/1ea1b315-e8cb-5a5f-99c5-c38d366f1bed
-- title:
--   T: exists hopf quotient ker eq torsion Ideal
-- statement:
--   The T construction uses the exists hopf quotient ker eq torsion Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHopfQuotientTorsionIdealStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHopfQuotientTorsionIdealStatement.lean#L8-L9

import Mathlib
import Definitions.hex_6c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHopfQuotientTorsionIdeal
import Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_af.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHopfQuotientTorsionIdealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Coalgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.HTPair
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_hopf_quotient_ker_eq_torsionIdeal : ∀ (O : Type) [CommRing O] (B : Type) [CommRing B] [HopfAlgebra O B] [IsCocomm O B] (n : ℕ), ∃ (D : Type) (_ : CommRing D) (_ : HopfAlgebra O D) (_ : IsCocomm O D) (π : B →ₐc[O] D), Function.Surjective π ∧ RingHom.ker π = torsionIdeal O B n := by sorry
