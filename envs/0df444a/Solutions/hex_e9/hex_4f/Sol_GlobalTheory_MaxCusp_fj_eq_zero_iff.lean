-- Prove2me | solution 1 for GlobalTheory.MaxCusp.fj_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:43:30.523919+00:00
-- url     : https://prove2.me/submissions/3795879a-599c-4e08-8207-cd0238cb7492

import Mathlib
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_b0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntegerRingSmulMemSubmodule
import Definitions.hex_d2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsMaximalMemSpan
import Theorems.hex_c3.hex_c0.Thm_GlobalTheory_MaxCusp_fj_spec
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_MaxCusp_Zb_dom
import Theorems.hex_ed.hex_40.Thm_GlobalTheory_MaxCusp_Zb_zero
import Theorems.hex_d7.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_Zb_dom
import Theorems.hex_d7.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientMatrices_Zb_zero
import Theorems.hex_0f.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCubeVolume_Zb_dom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.TorusFourier
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ}
variable (X : DataX E r) (la : Wt X.Ψ r) (P : Frame X.Ψ r → ℂ) (hP : X.IsSec la P)
  (hχ : ∀ γ ∈ X.Γ, (∀ v ∈ X.Λ, ∃ y ∈ X.Λ,
    Matrix.mulVec (γ : Matrix (Fin r) (Fin r) E) v - v = (X.g : E) • y) → X.χ la γ = 1)
include hP hχ
namespace GlobalTheory.MaxCusp
theorem _root_.solution {u : Fin d → Fin r → E} (hu : ∀ i k, herm X.Gm (u i) (u k) = 0)
    (hmem : ∀ i, u i ∈ X.Λ) {a : Fin d → E} (ha : ∑ i, a i • u i ∈ X.Λ) (ν : X.Ψ → ℝ) :
    (∀ x ∈ X.dom, X.fj la (∑ i, a i • u i) ν P x = 0) ↔
      ∀ χ, IsHerm χ → IsFreqZ X.toData X.g χ →
        (∀ τ, (chiAt X.toData χ (embC X.toData a) τ).re = ν τ) →
          ∀ x ∈ X.dom, fz X.toData u X.g χ P x = 0 := by
  constructor
  · intro h χ h1 h2 h3 x hx
    exact (fj_spec X la P hP hχ hu hmem ha ν hx).2.1
      (fun b hb => h _ (Zb_dom X.toData u hu b hb hx)) χ h1 h2 h3
  · intro h x hx
    have := (fj_spec X la P hP hχ hu hmem ha ν hx).2.2 (fun χ h1 h2 h3 => h χ h1 h2 h3 x hx) 0
      (hermSub X.Ψ d).zero_mem
    rwa [Zb_zero] at this
end GlobalTheory.MaxCusp
