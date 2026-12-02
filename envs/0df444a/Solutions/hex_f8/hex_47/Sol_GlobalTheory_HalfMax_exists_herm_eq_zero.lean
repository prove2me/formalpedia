-- Prove2me | solution 1 for GlobalTheory.HalfMax.exists_herm_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:40:53.885303+00:00
-- url     : https://prove2.me/submissions/41f6beb0-70c4-4b2e-b8e1-6802e6ad52c3

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_60.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PeriodicSchwarzLemma
import Definitions.hex_76.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaximumBoundField
import Definitions.hex_1e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPosLowerBoundNearMax
import Theorems.hex_51.hex_d6.Thm_P2M_GlobalTheory_HalfMax_c_pos__76d28d486147
import Theorems.hex_4e.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_hermC_emb
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_c6.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_FD_UnipotentCoefficientShift_eq_zero_of_conj_lt_one
import Theorems.hex_3f.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_FD_UnipotentCoefficientShift_norm_hermC_le_maj
import Theorems.hex_16.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_emb
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open NumberField Complex Filter ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate Topology Real
open GlobalTheory
open GlobalTheory.HalfMax
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.HalfMax
theorem _root_.solution (X : Data E r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ X.dom, ∀ v ∈ X.Λ,
      (∀ τ : X.Ψ, X.c τ * X.maj z τ (Data.emb τ.1 v) < δ) → herm X.Gm v v = 0 := by
  set S : ℝ := ∑ τ : X.Ψ, ‖τ.1 (X.den : E)‖ / X.c τ with hS
  have hterm : ∀ τ : X.Ψ, 0 ≤ ‖τ.1 (X.den : E)‖ / X.c τ := fun τ =>
    div_nonneg (norm_nonneg _) (c_pos' X τ).le
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun τ _ => hterm τ
  refine ⟨1 / (1 + S), by positivity, fun z hz v hv hsmall => ?_⟩
  have hden : (X.den : E) ≠ 0 := by exact_mod_cast X.den_ne
  refine (mul_eq_zero.1 (UnipotentCoefficientShift.eq_zero_of_conj_lt_one (X.Λ_int v hv v hv) ?_)).resolve_left hden
  intro σ
  have key : ∀ τ : X.Ψ, ‖τ.1 ((X.den : E) * herm X.Gm v v)‖ < 1 := fun τ => by
    have hc := c_pos' X τ
    have h1 : ‖τ.1 (herm X.Gm v v)‖ ≤ X.maj z τ (Data.emb τ.1 v) := by
      rw [← EmbeddingHermitianPairs.hermC_emb]
      exact UnipotentCoefficientShift.norm_hermC_le_maj hz τ (Data.emb τ.1 v)
    have h2 : ‖τ.1 (X.den : E)‖ / X.c τ ≤ S :=
      Finset.single_le_sum (f := fun τ : X.Ψ => ‖τ.1 (X.den : E)‖ / X.c τ)
        (fun σ _ => hterm σ) (Finset.mem_univ τ)
    have h3 := hsmall τ
    have h4 : X.c τ * ‖τ.1 (herm X.Gm v v)‖ ≤ 1 / (1 + S) :=
      (mul_le_mul_of_nonneg_left h1 hc.le).trans h3.le
    rw [map_mul, norm_mul]
    calc ‖τ.1 (X.den : E)‖ * ‖τ.1 (herm X.Gm v v)‖
        = (‖τ.1 (X.den : E)‖ / X.c τ) * (X.c τ * ‖τ.1 (herm X.Gm v v)‖) := by field_simp
      _ ≤ S * (1 / (1 + S)) := mul_le_mul h2 h4 (by positivity) hS0
      _ < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith
  by_cases hσ : σ ∈ X.Ψ
  · exact key ⟨σ, hσ⟩
  · have hc : NumberField.ComplexEmbedding.conjugate σ ∈ X.Ψ := by
      rw [X.cmType, NumberField.ComplexEmbedding.involutive_conjugate E σ]
      exact hσ
    have := key ⟨_, hc⟩
    simpa [NumberField.ComplexEmbedding.conjugate_coe_eq] using this
end GlobalTheory.HalfMax
