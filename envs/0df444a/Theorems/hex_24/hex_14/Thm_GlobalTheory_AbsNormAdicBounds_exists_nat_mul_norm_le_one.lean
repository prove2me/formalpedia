-- Prove2me | Theorems.hex_24.hex_14.Thm_GlobalTheory_AbsNormAdicBounds_exists_nat_mul_norm_le_one
-- name    : GlobalTheory.AbsNormAdicBounds.exists_nat_mul_norm_le_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:15:37.383264+00:00
-- url     : https://prove2.me/theorems/2414f210-193f-5b50-aa05-0acc3a2202c6
-- title:
--   Abs Norm Adic Bounds: exists nat mul norm le one
-- statement:
--   The Abs Norm Adic Bounds construction uses the exists nat mul norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsNatMulNormLeOne.lean#L37-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsNatMulNormLeOne.lean#L37-L62

import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_72.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNatMulNormLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField
open GlobalTheory GlobalTheory.AbsNormAdicBounds
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem GlobalTheory.AbsNormAdicBounds.exists_nat_mul_norm_le_one {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (H : ℝ) (hH : 1 ≤ H) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ H ∧
      ∀ y : v.adicCompletion F, ‖y‖ ≤ H → ‖(n : v.adicCompletion F) * y‖ ≤ 1 := by sorry
