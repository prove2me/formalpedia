-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth.entry_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:17:05.896806+00:00
-- url     : https://prove2.me/submissions/be3ff076-e514-407d-b0b0-7954a85df90a

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_d5.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CasChainA
import Definitions.hex_8f.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramSmoothPunctured
import Theorems.hex_e1.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_GramSmooth_ofCoords_mulVec
import Theorems.hex_a1.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_GramSmooth_im_form
import Theorems.hex_88.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_GramSmooth_ofCoords_inl
import Theorems.hex_74.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_GramSmooth_ofCoords_inr
import Theorems.hex_2b.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_GramSmooth_form_single
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeMetric GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth
open Matrix Filter Topology GroundTheory.Heights₂.Heights.Regular
open scoped ContDiff
variable {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth
theorem _root_.solution (H : Matrix (Fin g) (Fin g) ℂ) (p : Fin g ⊕ Fin g → Fin g → ℂ)
    (Em : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (hE : Em.det ≠ 0)
    (him : ∀ i j, (p i ⬝ᵥ H *ᵥ star (p j)).im = Em i j) :
    (realPeriods p).det ≠ 0 ∧ ∀ k l, H k l =
      (coordForm p Em (.inr k) (.inl l) : ℂ) + Complex.I * (coordForm p Em (.inl k) (.inl l) : ℂ) := by
  have key : ∀ x y, (ofCoords (realPeriods p *ᵥ x) ⬝ᵥ H *ᵥ star (ofCoords (realPeriods p *ᵥ y))).im
      = x ⬝ᵥ Em *ᵥ y := fun x y => by
    rw [ofCoords_mulVec, ofCoords_mulVec]
    exact im_form H p Em him x y
  have hdet : (realPeriods p).det ≠ 0 := by
    intro h
    obtain ⟨x, hx, hAx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    refine hE (Matrix.exists_vecMul_eq_zero_iff.1 ⟨x, hx, ?_⟩)
    funext j
    have h1 := key x (Pi.single j 1)
    have h0 : ofCoords (0 : Fin g ⊕ Fin g → ℝ) = 0 := by
      funext k; simp [ofCoords]
    rw [hAx, h0, zero_dotProduct, Complex.zero_im, Matrix.dotProduct_mulVec] at h1
    simpa using h1.symm
  refine ⟨hdet, ?_⟩
  have hinv : realPeriods p * (realPeriods p)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)
  have key2 : ∀ s t, (ofCoords (Pi.single s 1) ⬝ᵥ H *ᵥ star (ofCoords (Pi.single t 1))).im
      = coordForm p Em s t := fun s t => by
    have h1 := key ((realPeriods p)⁻¹ *ᵥ Pi.single s 1) ((realPeriods p)⁻¹ *ᵥ Pi.single t 1)
    rw [mulVec_mulVec, mulVec_mulVec, hinv, one_mulVec, one_mulVec] at h1
    rw [h1]
    have h2 : coordForm p Em s t = (Pi.single s 1 : Fin g ⊕ Fin g → ℝ) ⬝ᵥ
        coordForm p Em *ᵥ Pi.single t 1 := by simp
    rw [h2, coordForm, ← mulVec_mulVec, ← mulVec_mulVec, Matrix.dotProduct_mulVec (Pi.single s 1),
      vecMul_transpose]
  intro k l
  have hre := key2 (.inr k) (.inl l)
  have him' := key2 (.inl k) (.inl l)
  rw [ofCoords_inr, ofCoords_inl, form_single] at hre
  rw [ofCoords_inl k, ofCoords_inl l, form_single] at him'
  rw [← hre, ← him']
  apply Complex.ext <;> simp
end GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth
