-- Prove2me | Theorems.hex_41.hex_9d.Thm_GlobalTheory_CompanionTheory_MajIwa_dg_eq_scalar_mul
-- name    : GlobalTheory.CompanionTheory.MajIwa.dg_eq_scalar_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:26.537898+00:00
-- url     : https://prove2.me/theorems/419d4282-6247-59fc-a62d-153b68d3260e
-- title:
--   Maj Iwa: dg eq scalar mul
-- statement:
--   The Maj Iwa construction uses the dg eq scalar mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerNormDiagonalReduction.lean#L28-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerNormDiagonalReduction.lean#L28-L39

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_8e.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNormDiagonalReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajIwa

theorem GlobalTheory.CompanionTheory.MajIwa.dg_eq_scalar_mul (t1 t2 t3 : (𝔸[ℚ])ˣ) :
    (dg t1 t2 t3 : G3) = dg t3 t3 t3 * dg (t1 * t2⁻¹ * (t2 * t3⁻¹)) (t2 * t3⁻¹) 1 := by sorry
