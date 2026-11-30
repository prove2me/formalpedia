-- Prove2me | Theorems.hex_02.hex_ce.Thm_P2M_Formalism_BasicNotions_Examples__norm_le_one_iff_val_0f8871ec6817
-- name    : P2M_Formalism_BasicNotions_Examples__norm_le_one_iff_val_0f8871ec6817
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:46:21.379402+00:00
-- url     : https://prove2.me/theorems/02ce9172-ab13-56ef-bcec-c6d12a661f5c
-- title:
--   P2 M Formalism Basic Notions Examples  norm le one iff val 0f8871ec6817: P2 M Formalism Basic Notions Examples  norm le one iff val 0f8871ec6817
-- statement:
--   The P2 M Formalism Basic Notions Examples  norm le one iff val 0f8871ec6817 construction uses the P2 M Formalism Basic Notions Examples  norm le one iff val 0f8871ec6817 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExistsHomOfBasis.lean#L10-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExistsHomOfBasis.lean#L10-L34

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_3e.hex_6e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocG
import Definitions.hex_cd.hex_80.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsHomOfBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain

theorem P2M_Formalism_BasicNotions_Examples__norm_le_one_iff_val_0f8871ec6817 {F C : Type} [Field F] [NumberField F] [NormedField C] (φ : F →+* C)
    (w : HeightOneSpectrum (𝓞 F)) (h1 : ∀ x : 𝓞 F, ‖φ (x : F)‖ ≤ 1)
    (h2 : ∀ x : 𝓞 F, x ∈ w.asIdeal ↔ ‖φ (x : F)‖ < 1) (x : F) : ‖φ x‖ ≤ 1 ↔ w.valuation F x ≤ 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«norm_le_one_iff_val» := P2M_Formalism_BasicNotions_Examples__norm_le_one_iff_val_0f8871ec6817
