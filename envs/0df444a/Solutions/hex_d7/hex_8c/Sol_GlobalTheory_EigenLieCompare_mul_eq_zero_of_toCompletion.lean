-- Prove2me | solution 1 for GlobalTheory.EigenLieCompare.mul_eq_zero_of_toCompletion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:09:17.659356+00:00
-- url     : https://prove2.me/submissions/d3a9aff1-3d1d-4e04-8b9d-dafed1e37e4d

import Mathlib
import Definitions.hex_c2.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StAvDefs
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_2a.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ConjugatePlaceEigen
import Definitions.hex_fc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CotangentBidualToTangentFunctionInjective
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_91.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeometricallyConnectedOfIsPullbackOfSurjective
import Definitions.hex_85.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyPadicIntRingHomOfIsAdicComplete
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialLocal
import Definitions.hex_ad.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulEqZeroOfToCompletion
import Theorems.hex_1f.hex_3b.Thm_GlobalTheory_EigenLieCompare_tauExt_toPadic
import Theorems.hex_ae.hex_49.Thm_GlobalTheory_EigenLieCompare_exists_approx
import Theorems.hex_c3.hex_ef.Thm_GlobalTheory_EigenLieCompare_p_mem_plId
import Theorems.hex_b1.hex_c0.Thm_GlobalTheory_EigenLieCompare_mem_jacobson
import Theorems.hex_de.hex_88.Thm_GlobalTheory_EigenLieCompare_integers_Ow
import Theorems.hex_73.hex_fc.Thm_GlobalTheory_EigenLieCompare_valued_algebraMap
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_b3.hex_6e.Thm_GlobalTheory_GroupRingConst_powChar_apply
import Theorems.hex_ac.hex_cc.Thm_GlobalTheory_GroupRingConst_pt_single
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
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
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.GroupRingConst.powChar_apply
attribute [local simp] GlobalTheory.GroupRingConst.pt_single
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open GlobalTheory GlobalTheory.EigenLieCompare
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugatePlaceEigen GlobalTheory.HodgeTateCompare
variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [NumberField E]
  {w : HeightOneSpectrum (𝓞 E)}
variable [Algebra ℤ_[p] (Ow w)]
namespace GlobalTheory.EigenLieCompare
theorem _root_.solution (hw : IsOver p w) {e : PadicOrder p E}
    (he : IsPlaceIdem p w e) {x : PadicOrder p E}
    (hx : tauExt (p := p) (algebraMap (𝓞 E) (Ow w)) x = 0) : e * x = 0 := by
  let J := (⊥ : Ideal (PadicOrder p E)).jacobson
  haveI : IsNoetherianRing (PadicOrder p E) := Algebra.FiniteType.isNoetherianRing ℤ_[p] _
  have hH : IsHausdorff J (PadicOrder p E) := IsHausdorff.of_le_jacobson _ _ le_rfl
  have hJ : Ideal.span {e} * plId p w ≤ J := by
    refine Ideal.mul_le.2 fun a ha b hb => mem_jacobson fun u hu => ?_
    by_cases h : u = w
    · exact Ideal.mul_mem_left _ _ (h ▸ hb)
    · exact Ideal.mul_mem_right _ _
        ((Ideal.span_singleton_le_iff_mem _).2 (he.2.2 u hu h) ha)
  refine hH.haus _ fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  cases n with
  | zero => simp
  | succ n =>
  obtain ⟨a, y, rfl⟩ := exists_approx (n + 1) x
  have ha : a ∈ w.asIdeal ^ (n + 1) := by
    rw [map_add, map_mul, map_pow, map_natCast, tauExt_toPadic, add_eq_zero_iff_eq_neg] at hx
    rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem, ← valued_algebraMap]
    refine le_trans ((integers_Ow w).le_of_dvd
      (x := algebraMap (𝓞 E) (Ow w) ((p : 𝓞 E) ^ (n + 1))) ?_) ?_
    · rw [hx, map_pow, map_natCast]
      exact (dvd_mul_right _ _).neg_right
    · rw [valued_algebraMap, HeightOneSpectrum.intValuation_le_pow_iff_mem]
      exact Ideal.pow_mem_pow hw _
  rw [mul_add]
  refine add_mem (Ideal.pow_right_mono hJ _ ?_)
    (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow
      (mem_jacobson fun u hu => p_mem_plId hu) _)))
  rw [mul_pow, ← he.1.pow_succ_eq n, ← Ideal.map_pow]
  refine Ideal.mul_mem_mul (Ideal.pow_mem_pow ?_ _) (Ideal.mem_map_of_mem _ ha)
  rw [he.1.pow_succ_eq]
  exact Ideal.subset_span rfl
end GlobalTheory.EigenLieCompare
