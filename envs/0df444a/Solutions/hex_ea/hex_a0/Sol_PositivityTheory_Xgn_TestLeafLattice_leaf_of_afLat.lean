-- Prove2me | solution 1 for PositivityTheory.Xgn.TestLeafLattice.leaf_of_afLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:45:06.344183+00:00
-- url     : https://prove2.me/submissions/936a8313-6533-41b3-935a-33e947eecd41

import Mathlib
import Definitions.hex_5e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FromNAdd
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_67.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SymplecticPeriodMatrixIntegrality
import Definitions.hex_79.hex_36.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PolarisedAugmentationTheorem
import Definitions.hex_59.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAddEquiv
import Definitions.hex_fd.hex_06.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestLeafLattice
import Theorems.hex_6e.hex_e8.Thm_PositivityTheory_Xgn_TestLeafLattice_mem_pInt
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_4c.hex_16.Thm_PositivityTheory_HtPt_Rh_mem_pInt
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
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
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestLeafLattice
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
namespace PositivityTheory.Xgn.TestLeafLattice
theorem _root_.solution (p : ℕ) [Fact p.Prime] (cp : R) {I : Type} [Fintype I] [DecidableEq I]
    (M : Submodule R ((I → ZMod p) → C)) (h : ∀ l : I → R, cp • l ∈ afLat p M) : Leaf p cp M := by
  intro f hf
  obtain ⟨g, hg, hgl⟩ := h fun i => f (Pi.single i 1)
  refine ⟨g, hg, fun x => ?_⟩
  let fb : (I → ZMod p) →+ R ⧸ Ideal.span {(p : R)} := AddMonoidHom.mk' (fun x => Ideal.Quotient.mk _ (f x))
    fun x y => by
      rw [← map_add, Ideal.Quotient.eq, ← sub_sub]
      exact hf x y
  have hx : x = ∑ i, (x i).val • Pi.single i (1 : ZMod p) := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ hi => by rw [Pi.smul_apply, Pi.single_eq_of_ne hi.symm, smul_zero])
      (fun hj => absurd (Finset.mem_univ j) hj), Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, _root_.mul_one,
      ZMod.natCast_zmod_val]
  have h1 : (∑ i, f (Pi.single i 1) * ((x i).val : R)) - f x ∈ Ideal.span {(p : R)} := by
    rw [← Ideal.Quotient.eq]
    have h2 : fb x = ∑ i, (x i).val • fb (Pi.single i 1) := by
      conv_lhs => rw [hx]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_nsmul _ _ _
    have h3 : fb x = Ideal.Quotient.mk _ (f x) := rfl
    rw [← h3, h2, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, map_mul, map_natCast, nsmul_eq_mul]
    rfl
  have h4 := Submodule.add_mem _ (hgl x) (mem_pInt (C := C) (Ideal.mul_mem_left _ cp h1))
  convert h4 using 1
  simp only [Pi.smul_apply, smul_eq_mul, _root_.mul_assoc, ← Finset.mul_sum, mul_sub, map_sub]
  ring
end PositivityTheory.Xgn.TestLeafLattice
