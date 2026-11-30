-- Prove2me | Theorems.hex_3c.hex_1a.Thm_GlobalTheory_IsSymplecticBasis_toMatrix_mem
-- name    : GlobalTheory.IsSymplecticBasis.toMatrix_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T17:21:25.452731+00:00
-- url     : https://prove2.me/theorems/3c1a5876-f8fc-4eae-bc0b-7d5c89c1eb64
-- title:
--   Is Symplectic Basis: to Matrix mem
-- statement:
--   The Is Symplectic Basis construction uses the to Matrix mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsSymplecticBasisToMatrixOffDiagDvd.lean#L445-L447
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsSymplecticBasisToMatrixOffDiagDvd.lean#L445-L447

import Mathlib
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
import Definitions.hex_0c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSymplecticBasisToMatrixOffDiagDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Module Function
open private exists_symmetric_X_invertible_add_mul_of_ker_inter_eq_bot from
  Mathlib.LinearAlgebra.SymplecticGroup
open GlobalTheory
variable {R M l : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype l] [DecidableEq l]
  {B : LinearMap.BilinForm R M}

theorem GlobalTheory.IsSymplecticBasis.toMatrix_mem {b c : Basis (l ⊕ l) R M} (hb : IsSymplecticBasis B b)
    (hc : IsSymplecticBasis B c) (hB : B.IsAlt) : b.toMatrix c ∈ symplecticGroup l R := by sorry
