-- Prove2me | Theorems.hex_13.hex_59.Thm_GlobalTheory_TameTwist_sum_mul_eq_of_concentrated
-- name    : GlobalTheory.TameTwist.sum_mul_eq_of_concentrated
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:28:21.772478+00:00
-- url     : https://prove2.me/theorems/1359ab86-e151-5546-9771-1d7597fec4b3
-- title:
--   Tame Twist: sum mul eq of concentrated
-- statement:
--   The Tame Twist construction uses the sum mul eq of concentrated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateLocalEpsilonFactorMulTameChar.lean#L13-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateLocalEpsilonFactorMulTameChar.lean#L13-L63

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TupleConstantsNeZero
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_ca.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateLocalEpsilonFactorMulTameChar
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HeckeEps
open Formalism.L2.Host (unif atFin unif_spec IsUnitAt)
open GlobalTheory GlobalTheory.TameTwist

theorem GlobalTheory.TameTwist.sum_mul_eq_of_concentrated {U : Type} [CommGroup U] [Fintype U] (H : Subgroup U) (f g : U → ℂ)
    (hg : ∀ u, ∀ h ∈ H, g (u * h) = g u)
    (huniq : ∀ u v : U, (¬ ∃ h ∈ H, ∃ μ : ℂ, μ ≠ 1 ∧ ∀ k ∈ H, f (u * k * h) = μ * f (u * k)) →
      (¬ ∃ h ∈ H, ∃ μ : ℂ, μ ≠ 1 ∧ ∀ k ∈ H, f (v * k * h) = μ * f (v * k)) → u * v⁻¹ ∈ H) :
    ∃ u₀ : U, ∑ u, f u * g u = g u₀ * ∑ u, f u := by sorry
