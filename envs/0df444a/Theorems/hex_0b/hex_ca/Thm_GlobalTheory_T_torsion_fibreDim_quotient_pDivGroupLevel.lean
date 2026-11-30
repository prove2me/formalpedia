-- Prove2me | Theorems.hex_0b.hex_ca.Thm_GlobalTheory_T_torsion_fibreDim_quotient_pDivGroupLevel
-- name    : GlobalTheory.T.torsion_fibreDim_quotient_pDivGroupLevel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:53:45.745078+00:00
-- url     : https://prove2.me/theorems/0bcae4be-09fb-4544-b6ee-fa14f79471c8
-- title:
--   T: torsion fibre Dim quotient p Div Group Level
-- statement:
--   The T construction uses the torsion fibre Dim quotient p Div Group Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFibreDimQuotientPDivGroupLevelStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFibreDimQuotientPDivGroupLevelStatement.lean#L8-L9

import Mathlib
import Definitions.hex_9d.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFibreDimQuotientPDivGroupLevel
import Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_9a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFibreDimQuotientPDivGroupLevelStatement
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

theorem GlobalTheory.T.torsion_fibreDim_quotient_pDivGroupLevel : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] (G : PDivGroup p O) (k m : ℕ), 1 ≤ k → ∀ (B : Type) [CommRing B] [HopfAlgebra O B] [IsCocomm O B] [Module.Finite O B] [Module.Projective O B] (j : B →ₐc[O] G.A (k + m)) (ρ : G.A (k + m) →ₗ[O] B), (∀ b, ρ (j b) = b) → torsionIdeal O (G.A (k + m)) p ≤ kerIdeal j → ∀ q : PrimeSpectrum O, fibreDim (B ⧸ torsionIdeal O B (p ^ m)) q = p ^ (m * G.height) := by sorry
