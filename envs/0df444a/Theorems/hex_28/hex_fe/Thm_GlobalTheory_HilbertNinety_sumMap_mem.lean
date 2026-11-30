-- Prove2me | Theorems.hex_28.hex_fe.Thm_GlobalTheory_HilbertNinety_sumMap_mem
-- name    : GlobalTheory.HilbertNinety.sumMap_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:02:22.608847+00:00
-- url     : https://prove2.me/theorems/28fe5518-f028-5871-85c8-3f92167c37db
-- title:
--   Hilbert Ninety: sum Map mem
-- statement:
--   The Hilbert Ninety construction uses the sum Map mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoboundaryOfNormOneInSubalgebra.lean#L133-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoboundaryOfNormOneInSubalgebra.lean#L133-L136

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_03.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLinearEquivOfPiFinPowFiniteStatement
import Definitions.hex_6a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisDescentSemilinearBijectiveStatement
import Definitions.hex_df.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundaryOfNormOneInSubalgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.HilbertNinety
variable {F F' : Type} [Field F] [Field F'] [Algebra F F']

theorem GlobalTheory.HilbertNinety.sumMap_mem (s : F' ≃ₐ[F] F') {n : ℕ} (B : Subalgebra F' (Matrix (Fin n) (Fin n) F')) (δ : GL (Fin n) F')
    {ι : Type} [Fintype ι] (b : Module.Basis ι F F') (v : ι → keyP s B δ) :
    sumMap s B (keyP s B δ) b v ∈ B := by sorry
