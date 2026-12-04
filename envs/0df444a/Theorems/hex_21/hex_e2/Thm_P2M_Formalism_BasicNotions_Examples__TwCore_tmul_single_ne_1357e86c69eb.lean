-- Prove2me | Theorems.hex_21.hex_e2.Thm_P2M_Formalism_BasicNotions_Examples__TwCore_tmul_single_ne_1357e86c69eb
-- name    : P2M_Formalism_BasicNotions_Examples__TwCore_tmul_single_ne_1357e86c69eb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:06:15.808745+00:00
-- url     : https://prove2.me/theorems/21e27634-6702-5c82-bb1d-4aaf8b3f5501
-- title:
--   P2 M Formalism Basic Notions Examples  Tw Core tmul single ne 1357e86c69eb: P2 M Formalism Basic Notions Examples  Tw Core tmul single ne 1357e86c69eb
-- statement:
--   The P2 M Formalism Basic Notions Examples  Tw Core tmul single ne 1357e86c69eb construction uses the P2 M Formalism Basic Notions Examples  Tw Core tmul single ne 1357e86c69eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RangeInclEqSpan.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RangeInclEqSpan.lean#L50-L57

import Definitions.hex_e5.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TwCore
import Definitions.hex_ef.hex_83.Def_Formalism_LocalRingCardinality_SpanPowerMembership_BasisOfBasisF
import Definitions.hex_90.hex_9f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RangeInclEqSpan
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} [NumberField what₂.LL] [StarRing what₂.LL]
  {LL0 : IntermediateField ℚ what₂.LL} {N : NData R H what₂}
attribute [instance] NzIn.ixF NzIn.ixD NzIn.ixMF NzIn.ixMD
open Formalism.BasicNotions.Examples₂.TwCore
variable (C : TwCore R H what₂ LL0 N) (I : NzIn C)

theorem P2M_Formalism_BasicNotions_Examples__TwCore_tmul_single_ne_1357e86c69eb (A K : Type) [CommRing A] [Field K] [Algebra A K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (a : ι) : (1 : K) ⊗ₜ[A] (Pi.single a 1 : ι → A) ≠ 0 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«TwCore».«tmul_single_ne» := P2M_Formalism_BasicNotions_Examples__TwCore_tmul_single_ne_1357e86c69eb
