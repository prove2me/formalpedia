-- Prove2me | Theorems.hex_13.hex_8c.Thm_GlobalTheory_CompanionTheory_WhittakerIwasawa_diagonal_mul_diagonal_alt
-- name    : GlobalTheory.CompanionTheory.WhittakerIwasawa.diagonal_mul_diagonal_alt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:53.484338+00:00
-- url     : https://prove2.me/theorems/138c26d9-c48d-5366-9654-28cfc4b42ed5
-- title:
--   Whittaker Iwasawa: diagonal mul diagonal alt
-- statement:
--   The Whittaker Iwasawa construction uses the diagonal mul diagonal alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerIwasawaGrowthBound.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerIwasawaGrowthBound.lean#L17-L24

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_b3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerIwasawaGrowthBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerIwasawa

theorem GlobalTheory.CompanionTheory.WhittakerIwasawa.diagonal_mul_diagonal_alt {F : Type} [Field F] (t₁ t₂ b₁ b₂ : Fˣ) :
    Ad3.dg2 t₁ t₂ * Ad3.dg2 b₁ b₂ =
      Ad3.dg2 (t₂ * b₂) (t₂ * b₂) * Ad3.dg2 (t₁ * b₁ * (t₂ * b₂)⁻¹) 1 := by sorry
