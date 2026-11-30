-- Prove2me | solution 1 for GlobalTheory.ArchLen.block_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:16:15.434539+00:00
-- url     : https://prove2.me/submissions/1c4f013f-85ca-48d1-b192-a4938a6b890a

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_f7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FramePeriodsAlongIsotropicFlowAndBlockChangeStatement
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RiemannFormFramePeriodsEqMajorantStatement
import Definitions.hex_08.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HermFormRsmulRight
import Theorems.hex_da.hex_f7.Thm_GlobalTheory_ArchLen_hermForm_eq_sum
import Theorems.hex_48.hex_69.Thm_GlobalTheory_ArchLen_hermForm_block
import Theorems.hex_b7.hex_41.Thm_GlobalTheory_ArchLen_coeff_eq
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_9e.hex_22.Thm_GlobalTheory_FramePeriod_hermForm_block
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val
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



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open scoped Classical
open GlobalTheory GlobalTheory.ArchLen
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.ArchLen
theorem _root_.solution {g : ℕ} (Ψ : Finset (E →+* ℂ))
    (hΨ : ∀ τ : E →+* ℂ, τ ∈ Ψ ↔ ComplexEmbedding.conjugate τ ∉ Ψ) (ty : Fin g → (E →+* ℂ))
    (Hm : Matrix (Fin g) (Fin g) ℂ) (hpos : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm Hm z z).re)
    (hb : ∀ i j, ty i ≠ ty j → Hm i j = 0) (z : Fin g → ℂ) (m : Ψ → ℝ)
    (h : ∀ a : 𝓞 E, (hermForm Hm (fun j => ty j (a : E) * z j) (fun j => ty j (a : E) * z j)).re =
      ∑ τ : Ψ, ‖τ.1 (a : E)‖ ^ 2 * m τ) (ρ : E →+* ℂ) (τ' : Ψ)
    (hρ : τ'.1 = ρ ∨ ComplexEmbedding.conjugate τ'.1 = ρ) :
    (hermForm Hm (fun j => if ty j = ρ then z j else 0) (fun j => if ty j = ρ then z j else 0)).re ≤ m τ' := by
  have hnn : ∀ z : Fin g → ℂ, 0 ≤ (hermForm Hm z z).re := fun z => by
    by_cases hz : z = 0
    · simp [hz, hermForm]
    · exact (hpos z hz).le
  have cc2 : ∀ φ : E →+* ℂ, ComplexEmbedding.conjugate (ComplexEmbedding.conjugate φ) = φ := fun φ => by
    ext a; simp
  let π : (E →+* ℂ) → Ψ := fun φ => if hφ : φ ∈ Ψ then ⟨φ, hφ⟩ else
    ⟨ComplexEmbedding.conjugate φ, by by_contra h'; exact hφ ((hΨ φ).2 h')⟩
  have hπ : ∀ φ (a : E), ‖(π φ).1 a‖ = ‖φ a‖ := fun φ a => by
    by_cases hφ : φ ∈ Ψ
    · simp [π, hφ]
    · simp [π, hφ]
  have hπρ : π ρ = τ' := by
    rcases hρ with h1 | h1
    · subst h1; simp [π, τ'.2]
    · subst h1
      have := (hΨ τ'.1).1 τ'.2
      simp only [π, this, dif_neg, not_false_eq_true]
      exact Subtype.ext (cc2 _)
  set q : Fin g → ℂ := fun i => ∑ j, z i * Hm i j * (starRingEnd ℂ) (z j) with hq
  have key : m = fun τ => ∑ i, if π (ty i) = τ then (q i).re else 0 := by
    refine coeff_eq Ψ hΨ _ _ fun a => ?_
    rw [← h a, hermForm_eq_sum]
    have e1 : ∀ i, ∑ j, ty i (a : E) * z i * Hm i j * (starRingEnd ℂ) (ty j (a : E) * z j) =
        ((‖ty i (a : E)‖ ^ 2 : ℝ) : ℂ) * q i := fun i => by
      simp only [hq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : ty i = ty j
      · rw [← hij, map_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; ring
      · simp [hb i j hij]
    simp only [e1, Complex.re_sum, Complex.re_ofReal_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, hπ]
  have h1 := hermForm_block ty Hm hb (fun φ => φ = ρ) z
  have h2 := hermForm_block ty Hm hb (fun φ => π φ = τ' ∧ φ ≠ ρ) z
  have h3 := hnn (fun j => if π (ty j) = τ' ∧ ty j ≠ ρ then z j else 0)
  have h4 : m τ' = (∑ i, if ty i = ρ then q i else 0).re + (∑ i, if π (ty i) = τ' ∧ ty i ≠ ρ then q i else 0).re := by
    rw [key, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : ty i = ρ
    · simp [hi, hπρ]
    · by_cases hi' : π (ty i) = τ' <;> simp [hi, hi']
  have h5 : (∑ i, if π (ty i) = τ' ∧ ty i ≠ ρ then q i else 0).re ≥ 0 := by
    rw [h2] at h3
    exact h3
  have h6 : hermForm Hm (fun j => if ty j = ρ then z j else 0) (fun j => if ty j = ρ then z j else 0) =
      ∑ i, if ty i = ρ then q i else 0 := by convert h1
  rw [h6, h4]; linarith
end GlobalTheory.ArchLen
