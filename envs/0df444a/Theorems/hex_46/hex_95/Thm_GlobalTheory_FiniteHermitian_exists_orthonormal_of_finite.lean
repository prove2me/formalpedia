-- Prove2me | Theorems.hex_46.hex_95.Thm_GlobalTheory_FiniteHermitian_exists_orthonormal_of_finite
-- name    : GlobalTheory.FiniteHermitian.exists_orthonormal_of_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:33:01.871585+00:00
-- url     : https://prove2.me/theorems/46959162-c2cd-5cc9-a87e-af983ae14756
-- title:
--   Finite Hermitian: exists orthonormal of finite
-- statement:
--   The Finite Hermitian construction uses the exists orthonormal of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrthonormalOfFinite.lean#L202-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrthonormalOfFinite.lean#L202-L207

import Mathlib
import Definitions.hex_56.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthonormalBasisUnimodularHermitianLocalRi
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthonormalOfFinite
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.FiniteHermitian

theorem GlobalTheory.FiniteHermitian.exists_orthonormal_of_finite :
    ∀ (R : Type) [CommRing R] [Finite R] (s : R →+* R), (∀ x, s (s x) = x) → (∃ τ : R, τ + s τ = 1) → (∀ u : R, IsUnit u → s u = u → ∃ x : R, s x * x = u) → ∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) R), (Q.map s).transpose = Q → IsUnit Q → ∃ a : GL (Fin n) R, (a.1.map s).transpose * Q * a.1 = 1 := by sorry
