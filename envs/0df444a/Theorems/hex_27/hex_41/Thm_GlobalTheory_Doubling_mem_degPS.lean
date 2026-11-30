-- Prove2me | Theorems.hex_27.hex_41.Thm_GlobalTheory_Doubling_mem_degPS
-- name    : GlobalTheory.Doubling.mem_degPS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:07:01.034858+00:00
-- url     : https://prove2.me/theorems/27416ff1-ff40-593d-975b-e039a5dad4d0
-- title:
--   Doubling: mem deg PS
-- statement:
--   The Doubling construction uses the mem deg PS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/T2SpaceAdeleRing.lean#L387-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/T2SpaceAdeleRing.lean#L387-L390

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (L : Submodule (𝓞 E) (Fin n → E))
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D)
variable (a : GL (Fin V.rank) (AE D))

theorem GlobalTheory.Doubling.mem_degPS {μ : (AE D)ˣ →* Circle} {s : ℂ} {Φ : GA D (dblSp V) → ℂ} : Φ ∈ degPS V a μ s ↔
    (∀ (p : siegel V) (g : GA D (dblSp V)),
      Φ (p * g) = μ (aP V p) * npow (absA D (aP V p)) (s + (V.rank : ℂ) / 2) * Φ g) ∧
      Continuous Φ ∧ IsKFinite (Khat V a) Φ := by sorry
