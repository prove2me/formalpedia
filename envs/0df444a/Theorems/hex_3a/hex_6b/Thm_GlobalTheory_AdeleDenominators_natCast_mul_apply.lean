-- Prove2me | Theorems.hex_3a.hex_6b.Thm_GlobalTheory_AdeleDenominators_natCast_mul_apply
-- name    : GlobalTheory.AdeleDenominators.natCast_mul_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:17:12.158051+00:00
-- url     : https://prove2.me/theorems/3a6b5cd6-8797-4a06-81d4-959469ab6ab4
-- title:
--   Adele Denominators: nat Cast mul apply
-- statement:
--   The Adele Denominators construction uses the nat Cast mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NatCastMulApply.lean#L183-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NatCastMulApply.lean#L183-L185

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_22.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.AdeleDenominators

theorem GlobalTheory.AdeleDenominators.natCast_mul_apply {F : Type} [Field F] [NumberField F] (N : ℕ) (a : FiniteAdeleRing (𝓞 F) F)
    (v : HeightOneSpectrum (𝓞 F)) :
    ((N : FiniteAdeleRing (𝓞 F) F) * a) v = (N : v.adicCompletion F) * a v := by sorry
