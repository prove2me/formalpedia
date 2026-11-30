-- Prove2me | Theorems.hex_20.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_Sep_exists_eigen_op_discr
-- name    : GlobalTheory.CompanionTheory.Ar.Sandwich.Sep.exists_eigen_op_discr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:50:59.747798+00:00
-- url     : https://prove2.me/theorems/20ac0067-277d-5101-8a5c-d9d7ce7ec11d
-- title:
--   Sep: exists eigen op discr
-- statement:
--   The Sep construction uses the exists eigen op discr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsEigenOpDiscr.lean#L109-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsEigenOpDiscr.lean#L109-L144

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_f1.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsEigenOpDiscr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sandwich GlobalTheory.CompanionTheory.Ar.Sandwich.Sep
open NumberField Matrix

theorem GlobalTheory.CompanionTheory.Ar.Sandwich.Sep.exists_eigen_op_discr (E : Type) [Field E] [NumberField E] :
    ∃ (n : ℕ) (a b : Fin n → 𝓞 E), ∀ (R : Type) [CommRing R] (V : Type) [AddCommGroup V] [Module R V]
      (ρ : 𝓞 E →+* Module.End R V) (σ : 𝓞 E →+* R),
      (∀ v, ∑ i, σ (b i) • ρ (a i) v ∈ eigSp ρ σ) ∧
        ∀ v ∈ eigSp ρ σ, ∑ i, σ (b i) • ρ (a i) v = ((discr E : ℤ) : R) • v := by sorry
