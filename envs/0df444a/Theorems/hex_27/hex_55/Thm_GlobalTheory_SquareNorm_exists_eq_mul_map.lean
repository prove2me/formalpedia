-- Prove2me | Theorems.hex_27.hex_55.Thm_GlobalTheory_SquareNorm_exists_eq_mul_map
-- name    : GlobalTheory.SquareNorm.exists_eq_mul_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:08:59.418245+00:00
-- url     : https://prove2.me/theorems/2755389c-d49f-5651-b935-c033f37fb824
-- title:
--   Square Norm: exists eq mul map
-- statement:
--   The Square Norm construction uses the exists eq mul map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSquareAbsNormConjInvariantMovedPrimesIdeal.lean#L10-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSquareAbsNormConjInvariantMovedPrimesIdeal.lean#L10-L51

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSquareAbsNormConjInvariantMovedPrimesIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.SquareNorm
open NumberField IsDedekindDomain Formalism.L2.Pj

theorem GlobalTheory.SquareNorm.exists_eq_mul_map {R : Type} [CommRing R] [IsDedekindDomain R] (e : R ≃+* R) (he : ∀ x, e (e x) = x)
    (𝔡 : Ideal R) : 𝔡 ≠ ⊥ → 𝔡.map (e : R →+* R) = 𝔡 →
      (∀ P : Ideal R, P.IsPrime → 𝔡 ≤ P → P.map (e : R →+* R) ≠ P) →
      ∃ 𝔞 : Ideal R, 𝔡 = 𝔞 * 𝔞.map (e : R →+* R) := by sorry
