-- Prove2me | Theorems.hex_3d.hex_35.Thm_Formalism_IndefR_Eqv_exists_ellI_lin
-- name    : Formalism.IndefR.Eqv.exists_ellI_lin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:15:39.071372+00:00
-- url     : https://prove2.me/theorems/3d35f1af-2b51-5cf5-b97d-527756237d75
-- title:
--   Eqv: exists ell I lin
-- statement:
--   The Eqv construction uses the exists ell I lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IterPLin.lean#L61-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IterPLin.lean#L61-L67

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

theorem Formalism.IndefR.Eqv.exists_ellI_lin {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) (S T : HSp D) {r : ℕ}
    (C : Matrix (Fin T.rank) (Fin r) D.host.E) (μ : Measure (Mx D r S.rank)) [μ.IsAddHaarMeasure]
    (𝓕 : Set (Mx D r S.rank)) (h𝓕 : IsAddFundamentalDomain (ratMx D r S.rank) 𝓕 μ) :
    ∃ ℓ : (WO S T → ℂ) →ₗ[ℂ] ℂ, (∀ f, IsThetaFunO ψ S T f → ℓ f = ellI S T C μ 𝓕 f) ∧
      ∀ F, IsThetaFunO ψ S T F → ∀ B : ℝ, (∀ w, ‖F w‖ ≤ B) → ‖ℓ F‖ ≤ (μ 𝓕).toReal * B := by sorry
