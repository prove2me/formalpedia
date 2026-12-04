-- Prove2me | Theorems.hex_3f.hex_98.Thm_Formalism_IndefR_Eqv_exists_int_lin
-- name    : Formalism.IndefR.Eqv.exists_int_lin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:47:38.971459+00:00
-- url     : https://prove2.me/theorems/3f983a66-2979-5286-a9a9-02e7459d2902
-- title:
--   Eqv: exists int lin
-- statement:
--   The Eqv construction uses the exists int lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IterPLin.lean#L46-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IterPLin.lean#L46-L59

import Definitions.hex_fb.hex_8c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedContinuous
import Definitions.hex_0f.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IterPLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Eqv.exists_int_lin {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {S T : HSp D} {m n : ℕ}
    (φ : Mx D m n → WO S T) (hφ : Continuous φ) {μ : Measure (Mx D m n)} {s : Set (Mx D m n)} (hs : μ s < ⊤) :
    ∃ ℓ : (WO S T → ℂ) →ₗ[ℂ] ℂ, (∀ f, IsThetaFunO ψ S T f → ℓ f = ∫ x in s, f (φ x) ∂μ) ∧
      ∀ F, IsThetaFunO ψ S T F → ∀ B : ℝ, (∀ w, ‖F w‖ ≤ B) → ‖ℓ F‖ ≤ (μ s).toReal * B := by sorry
