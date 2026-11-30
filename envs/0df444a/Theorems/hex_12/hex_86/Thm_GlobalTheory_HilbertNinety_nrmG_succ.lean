-- Prove2me | Theorems.hex_12.hex_86.Thm_GlobalTheory_HilbertNinety_nrmG_succ
-- name    : GlobalTheory.HilbertNinety.nrmG_succ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:02:22.422632+00:00
-- url     : https://prove2.me/theorems/1286a101-3541-562d-9203-c641ebefa79d
-- title:
--   Hilbert Ninety: nrm G succ
-- statement:
--   The Hilbert Ninety construction uses the nrm G succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoboundaryOfNormOneInSubalgebra.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoboundaryOfNormOneInSubalgebra.lean#L33-L37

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

theorem GlobalTheory.HilbertNinety.nrmG_succ (s : F' ≃ₐ[F] F') {n : ℕ} (j : ℕ) (δ : GL (Fin n) F') :
    nrmG (galAct F F' n) s (j + 1) δ = nrmG (galAct F F' n) s j δ * galAct F F' n (s ^ j) δ := by sorry
