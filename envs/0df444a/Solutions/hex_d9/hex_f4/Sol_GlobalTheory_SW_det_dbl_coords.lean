-- Prove2me | solution 1 for GlobalTheory.SW.det_dbl_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:03:14.629768+00:00
-- url     : https://prove2.me/submissions/28fb2cee-b7d8-44af-aeb7-6cbc9f07421f

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_83.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetDoubledCoordinatesToRationalCoords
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open Matrix Complex NumberField MeasureTheory
open scoped ComplexConjugate ComplexOrder Real Classical
namespace _root_.GlobalTheory.SW
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (g : ℕ) (idx : Fin g ≃ X.Ψ × Fin r) (e : (Fin g ⊕ Fin g) ≃ _root_.GlobalTheory.SW.QI E r), ∃ c : ℂ, ∀ x₁ x₂ : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r, ∃ L : Matrix (_root_.GlobalTheory.SW.QI E r) (Fin g ⊕ Fin g) ℂ, (L.submatrix e id).det = c * ∏ τ : X.Ψ, ((_root_.GlobalTheory.SW.aLin X x₁ x₂ τ).det * (_root_.GlobalTheory.SW.aAnti X x₁ x₂ τ).det)⁻¹ ∧ ∀ (n : ℕ) (z₁ w : Fin n → Fin g → ℂ) (k : Fin n), _root_.GlobalTheory.SW.zetaOf X.Ψ (_root_.GlobalTheory.SW.dblz X idx x₁ x₂ z₁ w) (_root_.GlobalTheory.SW.dblz' X idx x₁ x₂ z₁ w) k = L *ᵥ Sum.elim (z₁ k) (w k) := by
  intro E _ _ _ r X g idx e
  set S := _root_.GlobalTheory.SW.DblDet.shuffle X.p0 idx
  refine ⟨LinearMap.det (LinearMap.funLeft ℂ ℂ e ∘ₗ _root_.GlobalTheory.SW.DblDet.coordMap X ∘ₗ
    (S : (Fin g ⊕ Fin g → ℂ) →ₗ[ℂ] _)), fun x₁ x₂ => ?_⟩
  set B := _root_.GlobalTheory.SW.DblDet.blocks (fun τ => (_root_.GlobalTheory.SW.aAnti X x₁ x₂ τ)⁻¹)
    (fun τ => (_root_.GlobalTheory.SW.aLin X x₁ x₂ τ)⁻¹)
  refine ⟨LinearMap.toMatrix' (_root_.GlobalTheory.SW.DblDet.coordMap X ∘ₗ B ∘ₗ
    (S : (Fin g ⊕ Fin g → ℂ) →ₗ[ℂ] _)), ?_, ?_⟩
  · have hsub : (LinearMap.toMatrix' (_root_.GlobalTheory.SW.DblDet.coordMap X ∘ₗ B ∘ₗ
        (S : (Fin g ⊕ Fin g → ℂ) →ₗ[ℂ] _))).submatrix e id =
        LinearMap.toMatrix' (LinearMap.funLeft ℂ ℂ e ∘ₗ _root_.GlobalTheory.SW.DblDet.coordMap X ∘ₗ B ∘ₗ
          (S : (Fin g ⊕ Fin g → ℂ) →ₗ[ℂ] _)) := by
      ext i j
      simp [LinearMap.toMatrix'_apply, LinearMap.funLeft_apply]
    have hsplit : LinearMap.funLeft ℂ ℂ e ∘ₗ _root_.GlobalTheory.SW.DblDet.coordMap X ∘ₗ B ∘ₗ
        (S : (Fin g ⊕ Fin g → ℂ) →ₗ[ℂ] _) =
        (LinearMap.funLeft ℂ ℂ e ∘ₗ _root_.GlobalTheory.SW.DblDet.coordMap X ∘ₗ
          (S : (Fin g ⊕ Fin g → ℂ) →ₗ[ℂ] _)) ∘ₗ
        ((S.symm : _ →ₗ[ℂ] (Fin g ⊕ Fin g → ℂ)) ∘ₗ B ∘ₗ
          (S.symm.symm : (Fin g ⊕ Fin g → ℂ) →ₗ[ℂ] _)) := by
      refine LinearMap.ext fun v => ?_
      simp
    rw [hsub, LinearMap.det_toMatrix', hsplit, LinearMap.det_comp, LinearMap.det_conj]
    congr 1
    simp only [B, _root_.GlobalTheory.SW.DblDet.blocks, LinearMap.det_prodMap, LinearMap.det_pi,
      LinearMap.det_toLin', Matrix.det_nonsing_inv, Ring.inverse_eq_inv', ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [mul_inv, mul_comm]
  · intro n z₁ w k
    rw [LinearMap.toMatrix'_mulVec]
    funext p
    simp [_root_.GlobalTheory.SW.zetaOf, _root_.GlobalTheory.SW.dblz,
      _root_.GlobalTheory.SW.dblz', _root_.GlobalTheory.SW.DblDet.coordMap, B, _root_.GlobalTheory.SW.DblDet.blocks, S,
      _root_.GlobalTheory.SW.DblDet.shuffle]
end _root_.GlobalTheory.SW
