-- Prove2me | Theorems.hex_07.hex_58.Thm_GlobalTheory_CompanionTheory_TameDecomp_exists_frob_pow_mul_pow_mul_inertia
-- name    : GlobalTheory.CompanionTheory.TameDecomp.exists_frob_pow_mul_pow_mul_inertia
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:08:39.733864+00:00
-- url     : https://prove2.me/theorems/07584a4b-5810-5074-98b1-307c52b8631a
-- title:
--   Tame Decomp: exists frob pow mul pow mul inertia
-- statement:
--   The Tame Decomp construction uses the exists frob pow mul pow mul inertia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DecompositionGroupFrobeniusFactor.lean#L9-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DecompositionGroupFrobeniusFactor.lean#L9-L48

import Mathlib
import Definitions.hex_c6.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNormalised_a407f4592f87c8cd
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_7d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DecompositionGroupFrobeniusFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Representation Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.Published GlobalTheory.Published.PoitouTate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TameDecomp

theorem GlobalTheory.CompanionTheory.TameDecomp.exists_frob_pow_mul_pow_mul_inertia : ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 F)), IsPlaceOver A v → ∀ φ : Dec (F := F) A, IsFrob (F := F) A (normV v) (φ : G F Ω) → ∀ N : ℕ, 0 < N → ∀ g : Dec (F := F) A, ∃ a < N, ∃ t i : Dec (F := F) A, (i : G F Ω) ∈ Ine (F := F) A ∧ g = φ ^ a * t ^ N * i := by sorry
