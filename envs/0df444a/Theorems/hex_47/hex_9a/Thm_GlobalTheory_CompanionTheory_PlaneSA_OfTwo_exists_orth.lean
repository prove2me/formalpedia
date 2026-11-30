-- Prove2me | Theorems.hex_47.hex_9a.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_exists_orth
-- name    : GlobalTheory.CompanionTheory.PlaneSA.OfTwo.exists_orth
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:46:14.469114+00:00
-- url     : https://prove2.me/theorems/479ad2bd-c563-5539-8a67-f8f2a4ad42f4
-- title:
--   Of Two: exists orth
-- statement:
--   The Of Two construction uses the exists orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfConjEq.lean#L157-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfConjEq.lean#L157-L207

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_fc.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemSupp
import Definitions.hex_7f.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeFrameEmbedding
import Definitions.hex_27.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfConjEq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Formalism.UG Sa2 Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.OfTwo
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
variable {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E}

theorem GlobalTheory.CompanionTheory.PlaneSA.OfTwo.exists_orth (hσ : ∀ x, σ (σ x) = x) (hJ : ∀ i j, σ (J j i) = J i j)
    (hfix : ∀ x : E, σ x = x → ∃ t : F, algebraMap F E t = x) {u₀ u₁ : Fin M → E}
    (hd : PlaneND σ J u₀ u₁) :
    ∃ (v₀ v₁ : Fin M → E) (a b : F), a ≠ 0 ∧ b ≠ 0 ∧ hf σ J v₀ v₀ = algebraMap F E a ∧
      hf σ J v₁ v₁ = algebraMap F E b ∧ hf σ J v₀ v₁ = 0 ∧ hf σ J v₁ v₀ = 0 ∧
      ∀ x, (hf σ J u₀ x = 0 ∧ hf σ J u₁ x = 0) ↔ (hf σ J v₀ x = 0 ∧ hf σ J v₁ x = 0) := by sorry
