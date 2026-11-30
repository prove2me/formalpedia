-- Prove2me | solution 1 for GlobalTheory.MaxCusp.exists_gamma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:16:27.270891+00:00
-- url     : https://prove2.me/submissions/131ed661-fa39-4d2b-91be-acb1b8cf986e

import Mathlib
import Definitions.hex_0f.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientSupportHolds
import Definitions.hex_45.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FixedPointImaginarySpan
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHermOfMemLZ
import Theorems.hex_32.hex_40.Thm_GlobalTheory_MaxCusp_herm_Mmat
import Theorems.hex_1b.hex_fe.Thm_GlobalTheory_MaxCusp_Mmat_cong
import Theorems.hex_6b.hex_29.Thm_ReciprocityTheory_ChartRestriction_G_FD_DataX_Mmat_cong
import Theorems.hex_82.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_FD_DataX_g_smul_mem
import Theorems.hex_98.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_Mmat_map
import Theorems.hex_e5.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_herm_Mmat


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
variable (Y : DataX E r)
namespace GlobalTheory.MaxCusp
theorem _root_.solution (u : Fin d → Fin r → E) (hiso : ∀ i k, herm Y.Gm (u i) (u k) = 0)
    (hmem : ∀ i, u i ∈ Y.Λ) (b : Y.Ψ → Fin d → Fin d → ℂ) (hb : b ∈ LZ Y.toData d Y.g) :
    ∃ γ ∈ Y.Γ, (∀ v ∈ Y.Λ, ∃ y ∈ Y.Λ,
        Matrix.mulVec (γ : Matrix (Fin r) (Fin r) E) v - v = (Y.g : E) • y) ∧
      ∀ τ, (γ : Matrix (Fin r) (Fin r) E).map τ.1 = zmat Y.toData u b τ := by
  obtain ⟨β, hβh, hβi, rfl⟩ := hb
  have hγc : ∀ v ∈ Y.Λ, ∃ y ∈ Y.Λ, Mmat Y.toData u β *ᵥ v - v = (Y.g : E) • y :=
    Mmat_cong Y u hmem β hβi
  have hγc' : ∀ v ∈ Y.Λ, ∃ y ∈ Y.Λ, Mmat Y.toData u (-β) *ᵥ v - v = (Y.g : E) • y :=
    Mmat_cong Y u hmem (-β) (fun i k => by
      obtain ⟨γ', h1, h2⟩ := hβi i k
      exact ⟨-γ', h1.neg, by simp [h2]⟩)
  have hstab : IsUStab Y.Gm Y.Λ (gam Y.toData u hiso β) := by
    refine ⟨fun x y => herm_Mmat Y.toData u hiso β hβh x y,
      fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · obtain ⟨y, hy, hyeq⟩ := hγc x hx
      have e1 : Mmat Y.toData u β *ᵥ x = x + (Y.g : E) • y := by rw [← hyeq]; abel
      show Mmat Y.toData u β *ᵥ x ∈ Y.Λ
      rw [e1]; exact Y.Λ.add_mem hx (Y.g_smul_mem hy)
    · change Mmat Y.toData u β *ᵥ x ∈ Y.Λ at hx
      have hinv : Mmat Y.toData u (-β) *ᵥ (Mmat Y.toData u β *ᵥ x) = x := by
        rw [Matrix.mulVec_mulVec, Mmat_mul _ u hiso, neg_add_cancel, Mmat_zero, Matrix.one_mulVec]
      obtain ⟨y, hy, hyeq⟩ := hγc' _ hx
      have e1 : Mmat Y.toData u (-β) *ᵥ (Mmat Y.toData u β *ᵥ x) =
          Mmat Y.toData u β *ᵥ x + (Y.g : E) • y := by
        rw [← hyeq]; abel
      rw [← hinv, e1]; exact Y.Λ.add_mem hx (Y.g_smul_mem hy)
  exact ⟨gam Y.toData u hiso β, Y.cong _ hstab hγc, hγc, fun τ => Mmat_map _ u β τ⟩
end GlobalTheory.MaxCusp
