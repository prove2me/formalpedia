-- Prove2me | Theorems.hex_45.hex_64.Thm_GlobalTheory_PDiv_exists_hopf_quotient_torsionIdeal
-- name    : GlobalTheory.PDiv.exists_hopf_quotient_torsionIdeal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:36:04.335549+00:00
-- url     : https://prove2.me/theorems/4564ef7e-7ed3-5b1b-b7cf-9867561e7650
-- title:
--   PDiv: exists hopf quotient torsion Ideal
-- statement:
--   The PDiv construction uses the exists hopf quotient torsion Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHopfQuotientTorsionIdeal.lean#L14-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHopfQuotientTorsionIdeal.lean#L14-L38

import Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_ae.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHopfIdealKerIdealOfBialgHom
import Definitions.hex_6c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHopfQuotientTorsionIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Coalgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.HTPair
open scoped TensorProduct
open GlobalTheory GlobalTheory.PDiv

theorem GlobalTheory.PDiv.exists_hopf_quotient_torsionIdeal :
    ∀ (O : Type) [CommRing O] (B : Type) [CommRing B] [HopfAlgebra O B] [IsCocomm O B] (n : ℕ),
      ∃ (D : Type) (_ : CommRing D) (_ : HopfAlgebra O D) (_ : IsCocomm O D) (π : B →ₐc[O] D),
        Function.Surjective π ∧ RingHom.ker π = torsionIdeal O B n := by sorry
