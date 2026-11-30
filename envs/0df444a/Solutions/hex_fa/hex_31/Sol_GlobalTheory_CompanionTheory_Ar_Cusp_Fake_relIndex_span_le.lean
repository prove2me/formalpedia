-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.Fake.relIndex_span_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:52:33.047071+00:00
-- url     : https://prove2.me/submissions/0bffbd41-7a6d-4848-8b3d-7f2af170f902

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_69.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsCuspDataForTorusInvariant
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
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
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Fake
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Fake
theorem _root_.solution {I : Submodule ℤ (Fin 2 → ℤ)} (hI : IsIsoSub sympForm I) {v : Fin 2 → ℤ}
    (hvI : v ∈ I) (hv : v ≠ 0) :
    (Submodule.span ℤ {v}).toAddSubgroup.relIndex I.toAddSubgroup ≠ 0 ∧
      (Submodule.span ℤ {v}).toAddSubgroup.relIndex I.toAddSubgroup ≤ sqLen v := by
  haveI : NeZero (sqLen v) := ⟨sqLen_ne_zero hv⟩
  let f : I.toAddSubgroup →+ ZMod (sqLen v) :=
    { toFun := fun w => (((w : Fin 2 → ℤ) 0 * v 0 + (w : Fin 2 → ℤ) 1 * v 1 : ℤ) : ZMod (sqLen v))
      map_zero' := by simp
      map_add' := fun a b => by
        simp only [AddSubgroup.coe_add, Pi.add_apply]
        push_cast; ring }
  have hker : f.ker ≤ (Submodule.span ℤ {v}).toAddSubgroup.addSubgroupOf I.toAddSubgroup := by
    intro w hw
    have h1 : ((sqLen v : ℕ) : ℤ) ∣ (w : Fin 2 → ℤ) 0 * v 0 + (w : Fin 2 → ℤ) 1 * v 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hw
    obtain ⟨k, hk⟩ := h1
    have h2 := hI v hvI w w.2
    rw [sympForm_apply] at h2
    have hN : ((sqLen v : ℕ) : ℤ) ≠ 0 := by exact_mod_cast sqLen_ne_zero hv
    have hs := sqLen_cast v
    rw [AddSubgroup.mem_addSubgroupOf]
    have e0 : k * v 0 = (w : Fin 2 → ℤ) 0 := by
      apply mul_left_cancel₀ hN
      linear_combination (-v 0) * hk - (w : Fin 2 → ℤ) 0 * hs + v 1 * h2
    have e1 : k * v 1 = (w : Fin 2 → ℤ) 1 := by
      apply mul_left_cancel₀ hN
      linear_combination (-v 1) * hk - (w : Fin 2 → ℤ) 1 * hs - v 0 * h2
    exact Submodule.mem_span_singleton.2 ⟨k, ext2 (by simpa using e0) (by simpa using e1)⟩
  have hdvd := AddSubgroup.index_dvd_of_le hker
  have hcard : f.ker.index = Nat.card f.range := AddSubgroup.index_ker f
  have hle : f.ker.index ≤ sqLen v := by
    rw [hcard]
    exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans (by simp)
  have hne : f.ker.index ≠ 0 := by
    rw [hcard]
    exact Nat.card_pos.ne'
  exact ⟨fun h => hne (Nat.eq_zero_of_zero_dvd (h ▸ hdvd)), (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd).trans hle⟩
end GlobalTheory.CompanionTheory.Ar.Cusp.Fake
