-- Prove2me | solution 1 for ReciprocityTheory.MultiplicativeHeights.SemiPt.semiPoint_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:21:59.243937+00:00
-- url     : https://prove2.me/submissions/ff9dd66a-46ea-4103-811b-80634b98149f

import Definitions.hex_98.hex_1b.Def_ReciprocityTheory_SemistableReduction_SemiDegZ
import Definitions.hex_80.hex_12.Def_Lemmata_GeneralBFactSecondAlt_Imports
import Definitions.hex_27.hex_47.Def_ReciprocityTheory_SemistableReduction_SemiDegZA
import Theorems.hex_12.hex_d8.Thm_ReciprocityTheory_MultiplicativeHeights_SemiPt_latDeg_L_nonneg
import Theorems.hex_bc.hex_cb.Thm_ReciprocityTheory_MultiplicativeHeights_SemiPt_clear_denom
import Theorems.hex_13.hex_5b.Thm_ReciprocityTheory_MultiplicativeHeights_SemiPt_kBasis_card
import Theorems.hex_6f.hex_ac.Thm_ReciprocityTheory_MultiplicativeHeights_SemiPt_g_ne_zero
import Theorems.hex_fb.hex_37.Thm_ReciprocityTheory_MultiplicativeHeights_SemiPt_adapted_semistable
import Theorems.hex_0e.hex_97.Thm_ReciprocityTheory_MultiplicativeHeights_SemiPt_detG_ne_zero
import Theorems.hex_b6.hex_59.Thm_ReciprocityTheory_MultiplicativeHeights_SemiPt_exists_adapted_majorant
import Theorems.hex_42.hex_04.Thm_ReciprocityTheory_MultiplicativeHeights_SemiPt_formM_change
import Theorems.hex_9b.hex_7e.Thm_ReciprocityTheory_MultiplicativeHeights_SemiPt_g_fix
import Theorems.hex_db.hex_6f.Thm_ReciprocityTheory_MultiplicativeHeights_SemiPt_kBasisIn_map
import Theorems.hex_d4.hex_e7.Thm_ReciprocityTheory_MultiplicativeHeights_SemiPt_latDeg_transport
import Theorems.hex_9c.hex_fe.Thm_ReciprocityTheory_MultiplicativeHeights_SemiPt_matLin_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.SemiPt
open Matrix NumberField ComplexConjugate
open scoped ComplexOrder
namespace ReciprocityTheory.MultiplicativeHeights.SemiPt
theorem _root_.solution (hW : WittBasisStatement) (hB : LatDegBasisStatement)
    (hN : IntegralIndexStatement) (hS : SelfDualIndexStatement) (hE : GradedExtStatement)
    (hA : AbsDetStatement) : SemiPointStatement := by
  intro K _ _ r S L hL hSD
  have hG := detG_ne_zero S L hL hSD
  obtain ⟨P, m, g, hP, h2m, hJ, haniso⟩ := hW K r S hG
  have hPu : IsUnit P.det := isUnit_iff_ne_zero.2 hP
  set Q := P⁻¹ with hQdef
  have hQ : Q.det ≠ 0 := by
    rw [hQdef, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hP
  set Lp := L.map (matLin Q) with hLpdef
  have hLp : Lp.FG := hL.1.map _
  have hfix := g_fix S P m g hJ
  have hg0 := g_ne_zero S m g haniso
  have hsp : ∀ v : Fin r → K, ∃ a : 𝓞 K, a ≠ 0 ∧ a • v ∈ Lp := by
    intro v
    obtain ⟨a, ha, hav⟩ := clear_denom L (P *ᵥ v) (by rw [hL.2]; exact Submodule.mem_top)
    refine ⟨a, ha, ⟨a • (P *ᵥ v), hav, ?_⟩⟩
    rw [map_smul, matLin_apply, Matrix.mulVec_mulVec, hQdef, Matrix.nonsing_inv_mul P hPu,
      Matrix.one_mulVec]
  have hint : ∀ x ∈ Lp, ∀ y ∈ Lp, IsIntegralElt (formM S.c (wittMat r m g) x y) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← hJ, formM_change, matLin_apply, matLin_apply, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hQdef, Matrix.mul_nonsing_inv P hPu, Matrix.one_mulVec,
      Matrix.one_mulVec]
    exact hSD.1 x hx y hy
  obtain ⟨dd, hdd, hsemi⟩ :=
    adapted_semistable hB hN hA hE S m g h2m hfix hg0 haniso Lp hLp hsp hint
  obtain ⟨M, hM⟩ := exists_adapted_majorant S P m g dd hP h2m hJ hdd hg0
  have hHeq : M.H = fun σ : K →+* ℂ => (Q.map σ)ᴴ * diagMet (adMet r m g dd) σ * Q.map σ :=
    funext hM
  have hsemiL : ∀ B : Submodule (𝓞 K) (Fin r → K), B ≤ L → ∀ (k : ℕ)
      (b : Fin k → Fin r → K), IsKBasisIn B b → latDeg M.H B b ≤ 0 := by
    intro B hB k b hb
    rw [hHeq, latDeg_transport _ Q hQ B b]
    exact hsemi _ (Submodule.map_mono hB) k _ (kBasisIn_map Q hQ B b hb)
  refine ⟨M, ?_, hsemiL⟩
  intro k b hb
  obtain rfl : k = r := kBasis_card L hL b hb
  exact le_antisymm (hsemiL L le_rfl k b hb) (latDeg_L_nonneg hS S M L hL hSD hG b hb)
end ReciprocityTheory.MultiplicativeHeights.SemiPt
