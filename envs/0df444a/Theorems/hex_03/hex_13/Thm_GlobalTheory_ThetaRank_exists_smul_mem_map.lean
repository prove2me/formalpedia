-- Prove2me | Theorems.hex_03.hex_13.Thm_GlobalTheory_ThetaRank_exists_smul_mem_map
-- name    : GlobalTheory.ThetaRank.exists_smul_mem_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:13:47.59065+00:00
-- url     : https://prove2.me/theorems/0313df9f-dbe2-4605-b92a-06f9f584d8bc
-- title:
--   Theta Rank: exists smul mem map
-- statement:
--   The Theta Rank construction uses the exists smul mem map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexRationalTmulCoord.lean#L205-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexRationalTmulCoord.lean#L205-L217

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ThetaSeriesDatumMemLevelTypeForms
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexRationalTmulCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaRank

theorem GlobalTheory.ThetaRank.exists_smul_mem_map {A K M W : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [CharZero A] [Field K]
    [CharZero K] [Algebra A K] [AddCommGroup M] [Module A M] [AddCommGroup W] [Module A W]
    (C : ClassDat A K M W) (Z : CxDat A M W) {Λ : Submodule A M} (hΛ : ∀ m, ∃ d : A, d ≠ 0 ∧ d • m ∈ Λ)
    {S : Submodule A W} {θ : M →ₗ[A] W} {e : W →ₗ[A] W} (h0 : C.ClassSum Λ θ)
    (h1 : Z.OrthSum S) (h2 : Z.PosScalar θ) (h3 : Z.GoodProj S e) {x : W} (hx : x ∈ S.map e) :
    ∃ c : A, c ≠ 0 ∧ c • x ∈ C.thetaReps.map e := by sorry
