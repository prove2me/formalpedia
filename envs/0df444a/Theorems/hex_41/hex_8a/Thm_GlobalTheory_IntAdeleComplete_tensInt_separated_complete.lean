-- Prove2me | Theorems.hex_41.hex_8a.Thm_GlobalTheory_IntAdeleComplete_tensInt_separated_complete
-- name    : GlobalTheory.IntAdeleComplete.tensInt_separated_complete
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:10:27.313242+00:00
-- url     : https://prove2.me/theorems/418a2d8d-ba4a-5646-8f60-bf3165445e9a
-- title:
--   Int Adele Complete: tens Int separated complete
-- statement:
--   The Int Adele Complete construction uses the tens Int separated complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmFiniteAdeleIntegralSeparatedComplete.lean#L67-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmFiniteAdeleIntegralSeparatedComplete.lean#L67-L106

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_eb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFiniteAdeleCompleteSeparated
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmFiniteAdeleIntegralSeparatedComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IntAdeleComplete
open Formalism.UG Formalism.UG.P
variable {E : Type} [Field E] [NumberField E]
local notation "𝔸" => FiniteAdeleRing (𝓞 ℚ) ℚ
local notation "𝒮" => tensInt (F := ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ) (intOE E) (intAd ℚ)

theorem GlobalTheory.IntAdeleComplete.tensInt_separated_complete (E : Type) [Field E] [NumberField E] :
    (∀ y : E ⊗[ℚ] 𝔸, (∀ N : ℕ, 0 < N →
      ∃ w ∈ tensInt (F := ℚ) 𝔸 (intOE E) (intAd ℚ), y = (N : E ⊗[ℚ] 𝔸) * w) → y = 0) ∧
    ∀ x : ℕ → E ⊗[ℚ] 𝔸, (∀ N, x N ∈ tensInt (F := ℚ) 𝔸 (intOE E) (intAd ℚ)) →
      (∀ N m : ℕ, 0 < N → 0 < m → ∃ w ∈ tensInt (F := ℚ) 𝔸 (intOE E) (intAd ℚ),
        x (N * m) = x N + (N : E ⊗[ℚ] 𝔸) * w) →
      ∃ y ∈ tensInt (F := ℚ) 𝔸 (intOE E) (intAd ℚ), ∀ N : ℕ, 0 < N →
        ∃ w ∈ tensInt (F := ℚ) 𝔸 (intOE E) (intAd ℚ), y = x N + (N : E ⊗[ℚ] 𝔸) * w := by sorry
