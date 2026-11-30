-- Prove2me | Theorems.hex_03.hex_8f.Thm_GlobalTheory_AbsNormAdicBounds_norm_absNorm_mul_le_one
-- name    : GlobalTheory.AbsNormAdicBounds.norm_absNorm_mul_le_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:09:51.494977+00:00
-- url     : https://prove2.me/theorems/038f904d-827c-572a-b502-4d274dcde7fa
-- title:
--   Abs Norm Adic Bounds: norm abs Norm mul le one
-- statement:
--   The Abs Norm Adic Bounds construction uses the norm abs Norm mul le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsNatMulNormLeOne.lean#L24-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsNatMulNormLeOne.lean#L24-L35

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

theorem GlobalTheory.AbsNormAdicBounds.norm_absNorm_mul_le_one :
    ‖((Ideal.absNorm v.asIdeal : ℕ) : v.adicCompletion F)‖ * (Ideal.absNorm v.asIdeal : ℝ) ≤ 1 := by sorry
