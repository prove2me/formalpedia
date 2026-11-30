-- Prove2me | solution 1 for GlobalTheory.MaxCusp.zmat_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T13:51:51.634169+00:00
-- url     : https://prove2.me/submissions/fa981f74-dcd1-492c-9818-e2e9e69c9ac3

import Mathlib
import Definitions.hex_0f.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientSupportHolds
import Definitions.hex_45.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FixedPointImaginarySpan
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHermOfMemLZ
import Theorems.hex_7b.hex_ea.Thm_GlobalTheory_MaxCusp_Am_mulVec
import Theorems.hex_16.hex_2a.Thm_GlobalTheory_MaxCusp_Cm_mulVec
import Theorems.hex_3b.hex_e8.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_Am_mulVec
import Theorems.hex_8e.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_Cm_mulVec
import Theorems.hex_28.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_zmat_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Matrix ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ}
variable (X : Data E r)
namespace GlobalTheory.MaxCusp
theorem _root_.solution (u : Fin d → Fin r → E) (b : X.Ψ → Fin d → Fin d → ℂ) (τ : X.Ψ)
    (v : Fin r → ℂ) :
    zmat X u b τ *ᵥ v = v + ∑ i, (-(I * X.c τ) *
      ∑ k, b τ i k * hermC τ.1 X.Gm v (Data.emb τ.1 (u k))) • Data.emb τ.1 (u i) := by
  rw [zmat_eq, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Am_mulVec]
  simp only [Cm_mulVec]
end GlobalTheory.MaxCusp
