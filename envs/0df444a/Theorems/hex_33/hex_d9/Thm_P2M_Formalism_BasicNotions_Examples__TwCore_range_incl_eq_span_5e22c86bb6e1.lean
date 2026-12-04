-- Prove2me | Theorems.hex_33.hex_d9.Thm_P2M_Formalism_BasicNotions_Examples__TwCore_range_incl_eq_span_5e22c86bb6e1
-- name    : P2M_Formalism_BasicNotions_Examples__TwCore_range_incl_eq_span_5e22c86bb6e1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:18:27.714056+00:00
-- url     : https://prove2.me/theorems/33d97dcd-b6f0-5b65-b16b-3d45105997f7
-- title:
--   P2 M Formalism Basic Notions Examples  Tw Core range incl eq span 5e22c86bb6e1: P2 M Formalism Basic Notions Examples  Tw Core range incl eq span 5e22c86bb6e1
-- statement:
--   The P2 M Formalism Basic Notions Examples  Tw Core range incl eq span 5e22c86bb6e1 construction uses the P2 M Formalism Basic Notions Examples  Tw Core range incl eq span 5e22c86bb6e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RangeInclEqSpan.lean#L210-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RangeInclEqSpan.lean#L210-L227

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
variable [hL : IsEmpty N.Loc]

theorem P2M_Formalism_BasicNotions_Examples__TwCore_range_incl_eq_span_5e22c86bb6e1 (A K : Type) [CommRing A] [CommRing K] [Algebra A K] (ι : Type) [Fintype ι] [DecidableEq ι] :
    LinearMap.range (incl A K ι) = Submodule.span A (Set.range fun a : ι => (Pi.single a 1 : ι → K)) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«TwCore».«range_incl_eq_span» := P2M_Formalism_BasicNotions_Examples__TwCore_range_incl_eq_span_5e22c86bb6e1
