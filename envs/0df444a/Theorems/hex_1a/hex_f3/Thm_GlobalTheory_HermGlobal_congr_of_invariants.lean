-- Prove2me | Theorems.hex_1a.hex_f3.Thm_GlobalTheory_HermGlobal_congr_of_invariants
-- name    : GlobalTheory.HermGlobal.congr_of_invariants
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T19:11:45.24586+00:00
-- url     : https://prove2.me/theorems/1af36194-7e85-495f-a609-51f95b3c62bc
-- title:
--   Herm Global: congr of invariants
-- statement:
--   The Herm Global construction uses the congr of invariants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/HermitianHassePrincipleHolds.lean#L333-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/HermitianHassePrincipleHolds.lean#L333-L358

import Mathlib
import Definitions.hex_34.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsOrthonormalOfUnimodular
import Definitions.hex_56.hex_ec.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_HermitianHassePrincipleHolds
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix TensorProduct ComplexConjugate
open GlobalTheory.LocalQuad GlobalTheory.LocalQuad.HermClass
open GlobalTheory GlobalTheory.HermGlobal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E ≃ₐ[F] E}
variable [Algebra.IsQuadraticExtension F E] {r : ℕ} {G G' : Matrix (Fin r) (Fin r) E}

theorem GlobalTheory.HermGlobal.congr_of_invariants (hσ : σ ≠ 1) (hG : ∀ a b, σ (G a b) = G b a)
    (hG' : ∀ a b, σ (G' a b) = G' b a) (hd : G.det ≠ 0) (hd' : G'.det ≠ 0)
    (hs : ∀ τ : E →+* ℂ, (∀ x, τ (σ x) = conj (τ x)) →
      GlobalTheory.Inertia.posIndex (G.map τ) = GlobalTheory.Inertia.posIndex (G'.map τ))
    (hn : ∃ x : E, G.det / G'.det = x * σ x) :
    ∃ P : Matrix (Fin r) (Fin r) E, P.det ≠ 0 ∧ G' = Pᵀ * G * P.map σ := by sorry
