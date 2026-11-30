-- Prove2me | Theorems.hex_05.hex_21.Thm_GlobalTheory_Doubling_apply_ioH_mul
-- name    : GlobalTheory.Doubling.apply_ioH_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:07:06.818165+00:00
-- url     : https://prove2.me/theorems/0521b4ce-70a8-5fc3-8eb4-d17afe411770
-- title:
--   Doubling: apply io H mul
-- statement:
--   The Doubling construction uses the apply io H mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/T2SpaceAdeleRing.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/T2SpaceAdeleRing.lean#L66-L70

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (ν : (R ⊗[F] E)ˣ →* ℝ≥0)
  (K : Subgroup (HA R σ Q))
variable {Q}
variable {σ ν K}
variable [TopologicalSpace R]

theorem GlobalTheory.Doubling.apply_ioH_mul (h : Q = dblGram finSumFinEquiv J) (hν : ∀ x, ν (conjUnit σ x) = ν x) (hJ : J.det ≠ 0)
    {μ : (R ⊗[F] E)ˣ →* Circle} {s : ℂ} {Φ : HA R σ Q → ℂ} (hΦ : Φ ∈ degPSH σ Q ν K μ s) (x g g' : HA R σ J) :
    Φ (ioH R σ h (x * g, x * g')) = μ (detH R σ J x) * Φ (ioH R σ h (g, g')) := by sorry
