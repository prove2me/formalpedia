-- Prove2me | solution 1 for GlobalTheory.FrameSign.im_hermForm_signed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:07:14.833328+00:00
-- url     : https://prove2.me/submissions/9fe6387e-753a-4876-bbc0-00644212e6a6

import Mathlib
import Definitions.hex_d1.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_RigFrame
import Definitions.hex_03.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmTypeLetterFrameColumnDictionary
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TriangularFrameMovesPeriodBlockTriangular
import Definitions.hex_ac.hex_94.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqOfImHermFormEq
import Definitions.hex_c3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameMulTriangularOrthonormal
import Definitions.hex_79.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemIffConjugateNotMem
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ImNegOfFramePeriodVector
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_1e.hex_d3.Thm_GlobalTheory_PeriodOnto_trace_eq_sum_re
import Theorems.hex_f5.hex_64.Thm_GlobalTheory_UnitFrame_im_sum_periods
import Theorems.hex_c1.hex_35.Thm_GlobalTheory_UnitFrame_trace_eq_sum_re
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


section
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Frames GlobalTheory.FrameUnif GlobalTheory.FrameNorm
open scoped Matrix nonZeroDivisors
namespace GlobalTheory.FrameSign
private theorem hermC_emb_eq_map_herm' {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (τ : E →+* ℂ)
    (Gm : Matrix (Fin r) (Fin r) E) (v w : Fin r → E) :
    hermC τ Gm (Data.emb τ v) (Data.emb τ w) = τ (herm Gm v w) := by
  simp only [hermC, herm, Data.emb, cc, map_sum, map_mul, IsCMField.complexEmbedding_complexConj]
private theorem re_emb' {E : Type} [Field E] [NumberField E] [IsCMField E] (τ : E →+* ℂ) (ξ : E)
    (hξ : cc ξ = -ξ) : (τ ξ).re = 0 := by
  have h1 : τ (cc ξ) = τ (-ξ) := by rw [hξ]
  rw [cc, IsCMField.complexEmbedding_complexConj, map_neg] at h1
  have h2 := congrArg Complex.re h1
  simp only [Complex.conj_re, Complex.neg_re] at h2
  linarith
private theorem im_hermForm_diagonal_eq_sum {g : ℕ} (c : Fin g → ℝ) (z w : Fin g → ℂ) :
    (hermForm (Matrix.diagonal fun k => ((c k : ℝ) : ℂ)) z w).im =
      ∑ k, c k * (z k * (starRingEnd ℂ) (w k)).im := by
  simp only [hermForm, dotProduct, Matrix.mulVec_diagonal, Complex.im_sum, Pi.star_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, Complex.im_ofReal_mul]
end GlobalTheory.FrameSign
end

set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Frames GlobalTheory.FrameUnif GlobalTheory.FrameNorm
open scoped Matrix nonZeroDivisors
open GlobalTheory GlobalTheory.FrameSign
namespace GlobalTheory.FrameSign
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} (q : ℕ) (ξ : E)
    (Gm : Matrix (Fin r) (Fin r) E) (Ψ : Finset (E →+* ℂ))
    (hΨ : ∀ τ : E →+* ℂ, τ ∈ Ψ ↔ ComplexEmbedding.conjugate τ ∉ Ψ) (idx : Fin g ≃ Ψ × Fin r)
    (hξ : cc ξ = -ξ) (x : Frame Ψ r)
    (hx : ∀ τ : Ψ, gram τ.1 Gm (mat x τ) = Matrix.diagonal fun a : Fin r => ((sgn q (a : ℕ) : ℝ) : ℂ))
    (P : (Fin r → E) → Fin g → ℂ)
    (hP : ∀ v k, P v k = if ((idx k).2 : ℕ) < q then
      hermC (idx k).1.1 Gm (col (mat x (idx k).1) (idx k).2) (Data.emb (idx k).1.1 v)
      else ((mat x (idx k).1)⁻¹ *ᵥ Data.emb (idx k).1.1 v) (idx k).2) (v w : Fin r → E) :
    (hermForm (Matrix.diagonal fun k => ((2 * ((idx k).1.1 ξ).im : ℝ) : ℂ)) (P v) (P w)).im =
      ((Algebra.trace ℚ E (ξ * herm Gm v w) : ℚ) : ℝ) := by
  classical
  rw [im_hermForm_diagonal_eq_sum (fun k => 2 * ((idx k).1.1 ξ).im), ← Equiv.sum_comp idx.symm, Fintype.sum_prod_type,
    GlobalTheory.UnitFrame.trace_eq_sum_re Ψ hΨ]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hsum := GlobalTheory.UnitFrame.im_sum_periods q τ.1 Gm (mat x τ) (hx τ) (Data.emb τ.1 v) (Data.emb τ.1 w)
  simp only [hP, Equiv.apply_symm_apply]
  rw [← Finset.mul_sum, ← Complex.im_sum, hsum, hermC_emb_eq_map_herm', map_mul, Complex.mul_re, re_emb' τ.1 ξ hξ]
  ring
end GlobalTheory.FrameSign
