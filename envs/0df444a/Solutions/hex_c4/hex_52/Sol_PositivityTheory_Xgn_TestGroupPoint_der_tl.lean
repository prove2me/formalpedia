-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.der_tl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:34:30.541737+00:00
-- url     : https://prove2.me/submissions/499670c4-3033-412b-b137-829665d6c351

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_b1.hex_7c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CntCoord
import Definitions.hex_76.hex_01.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaChar
import Definitions.hex_9c.hex_aa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DetUpdateRowDiagonal
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_61.hex_89.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MulMemPInt
import Theorems.hex_39.hex_93.Thm_PositivityTheory_Xgn_TestGroupPoint_der_one
import Theorems.hex_e1.hex_cf.Thm_PositivityTheory_Xgn_TestGroupPoint_der_mul
import Theorems.hex_c3.hex_52.Thm_PositivityTheory_Xgn_TestGroupPoint_mul_mem_pInt
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_ef.hex_8b.Thm_PositivityTheory_HtPt_Ra_pow_mem_order
import Theorems.hex_de.hex_fa.Thm_PositivityTheory_HtPt_Ra_tl_mem_order
import Theorems.hex_1e.hex_75.Thm_PositivityTheory_HtPt_Ra_val_nat_eq
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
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
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR PositivityTheory.HtPt.Ra
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C NNReal}
  {R : Type} [CommRing R] [Algebra R C] {I : Type} [Fintype I] [DecidableEq I]
variable {W : Type} [AddCommGroup W] [Module R W] {N : Type} [AddCommGroup N] [Fintype N] [DecidableEq N]
  {AA : HopfOrder (C := C) R N} {Dv : AA.carrier →ₗ[R] W}
omit [IsAlgClosed C]
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution (hv : v.Integers R) (hp : v (p : C) < 1) (hD : IsDerAt0 _ Dv) (hW : ∀ w : W, (p : R) • w = 0)
    (f : AA.carrier) (h1 : f.1 0 = 1) :
    Dv ⟨fun x => tl p (f.1 x), tl_mem_order hv p hp AA f.2⟩ = Dv f := by
  have hm : f.1 - 1 ∈ AA.carrier := AA.carrier.sub_mem f.2 AA.one_mem
  have h0 : (f.1 - 1) 0 ∈ pInt (C := C) R p := by
    rw [Pi.sub_apply, h1, Pi.one_apply, sub_self]; exact Submodule.zero_mem _
  have hr : ∀ k : ℕ, ∃ r : R, k ∈ Finset.Ico 1 p → algebraMap R C r = (-1) ^ (k - 1) / (k : C) := by
    intro k
    by_cases hk : k ∈ Finset.Ico 1 p
    · obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hk
      obtain ⟨r, hr⟩ := hv.exists_of_le_one (r := (-1) ^ (k - 1) / (k : C)) (by
        rw [map_div₀, val_nat_eq v p hp k h1 h2, map_pow, Valuation.map_neg, map_one, one_pow, div_one])
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose r hr using hr
  have e : (⟨fun x => tl p (f.1 x), tl_mem_order hv p hp AA f.2⟩ : AA.carrier) =
      ∑ k ∈ Finset.Ico 1 p, r k • (⟨(f.1 - 1) ^ k, pow_mem_order AA hm k⟩ : AA.carrier) := by
    refine Subtype.ext (funext fun x => ?_)
    rw [Submodule.coe_sum, Finset.sum_apply]
    change tl p (f.1 x) = _
    rw [tl]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def, hr k hk, Pi.pow_apply, Pi.sub_apply, Pi.one_apply]
    ring
  have h1m : 1 ∈ Finset.Ico 1 p := Finset.mem_Ico.2 ⟨le_rfl, (Fact.out : p.Prime).one_lt⟩
  rw [e, map_sum, Finset.sum_eq_single_of_mem 1 h1m]
  · have : r 1 = 1 := hv.hom_inj (by rw [hr 1 h1m]; simp)
    rw [this, one_smul]
    have e2 : (⟨(f.1 - 1) ^ 1, pow_mem_order AA hm 1⟩ : AA.carrier) = f - ⟨1, AA.one_mem⟩ :=
      Subtype.ext (pow_one _)
    rw [e2, map_sub, der_one hD, sub_zero]
  · intro k hk hk1
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by have := (Finset.mem_Ico.1 hk).1; omega⟩
    rw [map_smul, der_mul hD hW ⟨_, hm⟩ ⟨(f.1 - 1) * (f.1 - 1) ^ k, AA.mul_mem _ _ hm (pow_mem_order AA hm k)⟩ _
      (by change (f.1 - 1) ^ (k + 2) = (f.1 - 1) * ((f.1 - 1) * (f.1 - 1) ^ k); ring) h0
      (mul_mem_pInt (pow_mem_order AA hm k) h0), smul_zero]
end PositivityTheory.Xgn.TestGroupPoint
