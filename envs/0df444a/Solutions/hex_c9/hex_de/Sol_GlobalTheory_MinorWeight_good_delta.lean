-- Prove2me | solution 1 for GlobalTheory.MinorWeight.good_delta
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:41:34.487695+00:00
-- url     : https://prove2.me/submissions/447ee95c-03c9-4647-a3d0-e1f652cd1b12

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinorProductTorusWeightBlockTranslates
import Theorems.hex_31.hex_76.Thm_GlobalTheory_MinorWeight_good_mnr_ne
import Theorems.hex_21.hex_c5.Thm_GlobalTheory_MinorWeight_good_mnr_self
import Theorems.hex_fb.hex_54.Thm_GlobalTheory_MinorWeight_good_mul
import Theorems.hex_c6.hex_bc.Thm_GlobalTheory_MinorWeight_good_pow
import Theorems.hex_79.hex_6b.Thm_GlobalTheory_MinorWeight_good_prod
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MinorWeight
variable {D : D7} {m n : ℕ}
theorem solution (p q : D.what₂.Tau → ℕ) (ap am : D.what₂.Tau → ℕ → ℕ) (τ : D.what₂.Tau) :
    ∃ e, Good τ (p τ) (delta p q ap am : MvPolynomial (FVar D m n) ℂ) e := by
  unfold delta deltaAt
  refine good_prod _ _ fun ρ _ => good_mul (good_prod _ _ fun i _ => good_pow ?_ _) (good_prod _ _ fun i _ => good_pow ?_ _)
  · have h : (minorPlus ρ (i + 1) : MvPolynomial (FVar D m n) ℂ) = mnr ρ 0 (i + 1) (fun α => α) := by
      simp [minorPlus, mnr]
    rw [h]
    by_cases hρ : ρ = τ
    · subst hρ; exact good_mnr_self _ _ _ _ (Or.inl rfl) _
    · exact good_mnr_ne hρ _ _ _ _
  · have h : (minorMinus ρ (p ρ) (i + 1) : MvPolynomial (FVar D m n) ℂ) =
        mnr ρ (p ρ) (i + 1) (fun α => n - (i + 1) + α) := rfl
    rw [h]
    by_cases hρ : ρ = τ
    · subst hρ; exact good_mnr_self _ _ _ _ (Or.inr rfl) _
    · exact good_mnr_ne hρ _ _ _ _
