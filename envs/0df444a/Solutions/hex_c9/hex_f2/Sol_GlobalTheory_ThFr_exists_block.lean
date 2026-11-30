-- Prove2me | solution 1 for GlobalTheory.ThFr.exists_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:40:32.434027+00:00
-- url     : https://prove2.me/submissions/80590b8f-0654-4abc-b30b-0a5912e2199f

import Mathlib
import Definitions.hex_a6.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowCoefficientBounds
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MatRmulUnipMulHeadProj
import Definitions.hex_b7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsSymplecticCoordinatesAdapted
import Definitions.hex_d3.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHarmonicAndMemMinorSpan
import Theorems.hex_ff.hex_dc.Thm_GlobalTheory_ThFr_mix_self
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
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
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ThFr.mix_self
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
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
open NumberField Matrix Complex
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
namespace GlobalTheory.ThFr
theorem _root_.solution (p : ℕ) (w l : Fin r → ℂ) (h : ∑ a, w a * l a = 0) {a₀ c₀ : Fin r}
    (ha : (a₀ : ℕ) < p) (hc : p ≤ (c₀ : ℕ)) (hl : l a₀ ≠ 0) (hw : w c₀ ≠ 0) :
    ∃ K : Fin r → Fin r → ℂ,
      (∀ a : Fin r, ∑ c : Fin r, (if p ≤ (c : ℕ) then K a c * w c else 0) = w a) ∧
      ∀ c : Fin r, ∑ a : Fin r, (if (a : ℕ) < p then K a c * l a else 0) = -l c := by
  obtain ⟨d, hd⟩ : ∃ d : Fin r → ℂ, ∑ c : Fin r, (if p ≤ (c : ℕ) then d c * w c else 0) = 1 :=
    ⟨Pi.single c₀ (w c₀)⁻¹, by rw [Finset.sum_eq_single c₀] <;> simp +contextual [hc, hw]⟩
  obtain ⟨e, he⟩ : ∃ e : Fin r → ℂ, ∑ a : Fin r, (if (a : ℕ) < p then e a * l a else 0) = 1 :=
    ⟨Pi.single a₀ (l a₀)⁻¹, by rw [Finset.sum_eq_single a₀] <;> simp +contextual [ha, hl]⟩
  obtain ⟨t, ht⟩ : ∃ t, t = ∑ a : Fin r, if (a : ℕ) < p then w a * l a else 0 := ⟨_, rfl⟩
  have ht' : ∑ c : Fin r, (if p ≤ (c : ℕ) then l c * w c else 0) = -t := by
    rw [eq_neg_iff_add_eq_zero, ht, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans h
    rcases lt_or_ge (a : ℕ) p with h | h
    · simp [h, not_le.2 h]
    · simp [h, not_lt.2 h, mul_comm]
  refine ⟨fun a c => w a * d c - e a * l c - t * e a * d c, fun a => ?_, fun c => ?_⟩
  · calc _ = (w a - t * e a) * ∑ c : Fin r, (if p ≤ (c : ℕ) then d c * w c else 0) -
          e a * ∑ c : Fin r, (if p ≤ (c : ℕ) then l c * w c else 0) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          split_ifs <;> ring
      _ = w a := by rw [hd, ht']; ring
  · calc _ = d c * ∑ a : Fin r, (if (a : ℕ) < p then w a * l a else 0) -
          (l c + t * d c) * ∑ a : Fin r, (if (a : ℕ) < p then e a * l a else 0) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          split_ifs <;> ring
      _ = -l c := by rw [he, ← ht]; ring
end GlobalTheory.ThFr
