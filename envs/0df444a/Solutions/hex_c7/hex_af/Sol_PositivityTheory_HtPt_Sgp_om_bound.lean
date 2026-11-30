-- Prove2me | solution 1 for PositivityTheory.HtPt.Sgp.om_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:45:23.812614+00:00
-- url     : https://prove2.me/submissions/94135427-06a0-48cb-ac21-a00d9b53a4f0

import Mathlib
import Definitions.hex_fb.hex_e5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValLeOfMem
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
import Definitions.hex_1e.hex_6e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CompMemAddFun
import Definitions.hex_32.hex_38.Def_ReciprocityTheory_DualLattices_HasLenLeOfSurj
import Definitions.hex_ac.hex_90.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ValCastSub
import Theorems.hex_46.hex_0c.Thm_PositivityTheory_HtPt_Sgp_surj_aug
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_7c.hex_2c.Thm_ReciprocityTheory_PGsh_Up_hasLen_le_of_surj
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
open NumberField ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.Num.FamEx
open PositivityTheory.Xgn.TestGroupPoint
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Sgp
variable {R : Type} [CommRing R]
variable {C : Type} [Field C] [Algebra R C] {v : Valuation C NNReal}
namespace PositivityTheory.HtPt.Sgp
theorem _root_.solution (hv : v.Integers R) {N : Type} [AddCommGroup N] [Fintype N] [DecidableEq N]
    (AA : HopfOrder (C := C) R N) {p g : ℕ} (Dv : AA.carrier →ₗ[R] LieDualModP p R g) (hD : IsDerAt0 _ Dv)
    (S : Set (Fin g → R)) (hS : Submodule.span R S = ⊤)
    (hs : ∀ u ∈ S, ∃ f : AA.carrier, f.1 0 = 0 ∧ Dv f = Submodule.Quotient.mk u) {cO : NNReal}
    (hO : HasLen v R (OmAA AA.carrier) cO) : cO ≤ v (p : C) ^ g := by
  set F := qq p R g ∘ₗ Dv ∘ₗ Submodule.inclusion (aug_le AA.carrier) with hFdef
  have hF : Function.Surjective F := surj_aug Dv S hS hs
  have hsq : sqIdeal (augIdeal AA.carrier) ≤
      Submodule.map (augIdeal AA.carrier).subtype (LinearMap.ker F) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, hf, f', hf', rfl⟩
    have hf2 : f ∈ AA.carrier ⊓ LinearMap.ker (LinearMap.proj 0) := hf
    have hf'2 : f' ∈ AA.carrier ⊓ LinearMap.ker (LinearMap.proj 0) := hf'
    have h0 : f 0 = 0 := by simpa using LinearMap.mem_ker.1 hf2.2
    have h0' : f' 0 = 0 := by simpa using LinearMap.mem_ker.1 hf'2.2
    have hmul : f * f' ∈ AA.carrier := AA.mul_mem f f' hf2.1 hf'2.1
    have hmem : f * f' ∈ augIdeal AA.carrier := by
      show f * f' ∈ AA.carrier ⊓ LinearMap.ker (LinearMap.proj 0)
      refine Submodule.mem_inf.2 ⟨hmul, LinearMap.mem_ker.2 ?_⟩
      simp [h0]
    refine ⟨⟨f * f', hmem⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hD0 := hD ⟨f, hf2.1⟩ ⟨f', hf'2.1⟩ ⟨f * f', hmul⟩ 0 0 rfl
      (by rw [map_zero]; exact h0.symm) (by rw [map_zero]; exact h0'.symm)
    have hinc : Submodule.inclusion (aug_le AA.carrier) ⟨f * f', hmem⟩ = ⟨f * f', hmul⟩ := rfl
    simp only [hFdef, LinearMap.coe_comp, Function.comp_apply, hinc, hD0, zero_smul, add_zero, map_zero]
  have hle : Submodule.comap (augIdeal AA.carrier).subtype (sqIdeal (augIdeal AA.carrier)) ≤
      LinearMap.ker F := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hsq hx
    have hyx' : y = x := Subtype.ext hyx
    rw [← hyx']
    exact hy
  refine (hasLen_le_of_surj hv hO (p : R) g (Submodule.liftQ _ F hle) ?_).trans_eq ?_
  · intro w
    obtain ⟨a, ha⟩ := hF w
    exact ⟨Submodule.Quotient.mk a, by rw [Submodule.liftQ_apply]; exact ha⟩
  · rw [map_natCast]
end PositivityTheory.HtPt.Sgp
