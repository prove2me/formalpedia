-- Prove2me | Theorems.hex_28.hex_cd.Thm_GlobalTheory_IntAdeleComplete_comb_mem
-- name    : GlobalTheory.IntAdeleComplete.comb_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:08:29.87771+00:00
-- url     : https://prove2.me/theorems/28cd5c82-c89c-55dc-900a-3cc2b83166c1
-- title:
--   Int Adele Complete: comb mem
-- statement:
--   The Int Adele Complete construction uses the comb mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmFiniteAdeleIntegralSeparatedComplete.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmFiniteAdeleIntegralSeparatedComplete.lean#L48-L51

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

theorem GlobalTheory.IntAdeleComplete.comb_mem (r : Fin (Module.finrank ℤ (𝓞 E)) → 𝔸) (hr : ∀ j, r j ∈ intAd ℚ) :
    comb r ∈ 𝒮 := by sorry
