-- Prove2me | Theorems.hex_1d.hex_28.Thm_GlobalTheory_T_centralIdempotents_simpleFDRep_finite_finsum_eq_one
-- name    : GlobalTheory.T.centralIdempotents_simpleFDRep_finite_finsum_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:18:49.570616+00:00
-- url     : https://prove2.me/theorems/1d289ae3-6352-5ca2-aff2-f6f061e47447
-- title:
--   T: central Idempotents simple FDRep finite finsum eq one
-- statement:
--   The T construction uses the central Idempotents simple FDRep finite finsum eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralIdempotentsSimpleFDRepFiniteFinsumEqOneStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralIdempotentsSimpleFDRepFiniteFinsumEqOneStatement.lean#L10-L11

import Mathlib
import Definitions.hex_e1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentsSimpleFDRepFiniteFinsumEqOne
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_38.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwoBlockEqZeroIff
import Definitions.hex_36.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentsSimpleFDRepFiniteFinsumEqOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IrreducibleCountingLemmas.TYPES Formalism.L2.NT GlobalTheory.SerOSys
open Polynomial CategoryTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.centralIdempotents_simpleFDRep_finite_finsum_eq_one : ∀ (Γ : Type) [Group Γ] [Fintype Γ], {z : MonoidAlgebra ℂ Γ | ∃ τ : FDRep ℂ Γ, Simple τ ∧ zIdem τ = z}.Finite ∧ ∑ᶠ z ∈ {z : MonoidAlgebra ℂ Γ | ∃ τ : FDRep ℂ Γ, Simple τ ∧ zIdem τ = z}, z = 1 := by sorry
