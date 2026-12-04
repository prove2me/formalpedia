-- Prove2me | solution 1 for GlobalTheory.ProjSelf.exists_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:00:44.857686+00:00
-- url     : https://prove2.me/submissions/991c921f-57ad-438f-abca-e0d88c8aac5e

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_0f.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_BiextCoeffSecondLinear
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_42.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquarStatement
import Definitions.hex_70.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsIntegralEndOfLadicActionLimitStatement
import Definitions.hex_cd.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsGaugeAdjointIntegralEndPairAddStatement
import Definitions.hex_f0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeAdjointEndPairElementaryBlockStatement
import Definitions.hex_1b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LimitIdempotentRangeLeSumEigenspacesStatement
import Definitions.hex_ff.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HasGaugeAdjointLieProjectorsSelfConjugatePlace
import Theorems.hex_5b.hex_0a.Thm_GlobalTheory_ProjSelf_IsLim_eig
import Theorems.hex_17.hex_8e.Thm_GlobalTheory_ProjSelf_IsLim_absorb
import Theorems.hex_17.hex_22.Thm_GlobalTheory_ProjSelf_idem_lift
import Theorems.hex_93.hex_25.Thm_GlobalTheory_ProjSelf_idem_cauchy
import Theorems.hex_9a.hex_92.Thm_GlobalTheory_ProjSelf_exists_seq
import Theorems.hex_b7.hex_87.Thm_GlobalTheory_ProjSelf_exists_lin
import Theorems.hex_9c.hex_35.Thm_Formalism_L2_FormalSeriesBounds_Van_mul_right
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_94.hex_7d.Thm_GlobalTheory_FormalInv_substAlgEquiv_apply
import Theorems.hex_e5.hex_53.Thm_GlobalTheory_FormalInv_substAlgEquiv_symm_apply
import Theorems.hex_71.hex_05.Thm_GlobalTheory_FormalInv_sumFamily_inl
import Theorems.hex_49.hex_3c.Thm_GlobalTheory_FormalInv_sumFamily_inr
import Theorems.hex_0c.hex_8a.Thm_GlobalTheory_T_exists_integralEnd_of_ladic_action_limit
import Theorems.hex_ca.hex_31.Thm_GlobalTheory_T_limitIdempotent_range_le_sum_eigenspaces
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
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
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_apply
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_symm_apply
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inl
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inr
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.ProjSelf
variable {C : Type} [Field C] {V : VF C}
variable [CharZero C] {O : Type} [CommRing O] [StarRing O] {dd : ℕ} (Y : FBChart C V O dd)
variable {d : ℕ} [NeZero d] {I0 : Type} [Fintype I0] (p : SelfData Y d I0)
namespace GlobalTheory.ProjSelf
theorem _root_.solution : ∃ b : (Fin dd → C) → I0 → C, ∀ φ : ZMod d → C,
    (∀ N : ℕ, ∃ x : O, ∀ a, V.Ge N (φ a - p.em a x)) →
    ∃ M M' : Matrix (Fin dd) (Fin dd) C, IsEnd (rawOne Y) V M M' ∧ IsEnd (rawOne Y) V M' M ∧
      (∀ c, M.mulVec (p.e c) = φ (p.ty0 c) • p.e c) ∧ (∀ c, M'.mulVec (p.e c) = φ (p.ty0 c + p.hd) • p.e c) ∧
      (∀ v, M.mulVec v = M.mulVec (∑ c, b v c • p.e c)) ∧ ∀ v, M'.mulVec v = M'.mulVec (∑ c, b v c • p.e c) := by
  have := Y.algClosed
  obtain ⟨L, hL, hLi⟩ := exists_lin Y
  obtain ⟨ε, h0, h1, hP⟩ := p.em_unr
  obtain ⟨E, -, -, -, hE, -⟩ := GlobalTheory.T.exists_integralEnd_of_ladic_action_limit C V O dd Y 0 _ (rawOne Y) rfl rfl rfl (fun n => ε ^ (V.l ^ n))
    (idem_cauchy h0)
  simp only [← hL] at hE
  have hb : ∀ v, ∃ b : I0 → C, E.mulVec v = ∑ c, b c • p.e c := by
    intro v
    obtain ⟨w, hw, hv⟩ := GlobalTheory.T.limitIdempotent_range_le_sum_eigenspaces C V O (Fin dd) L hLi d p.em p.em_int p.em_frob ε h0 hP E hE v
    choose b _ hb using fun a => p.e_full a (w a) fun x => by rw [← hL, hw]
    refine ⟨fun c => ∑ a, b a c, ?_⟩
    rw [hv]
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => hb a
  choose b hb using hb
  refine ⟨b, fun φ hφ => ?_⟩
  obtain ⟨s, hs, hsd, hsl⟩ := exists_seq p.em p.em_int h0 h1 hP φ hφ
  obtain ⟨M, M', e1, e2, hM, hM'⟩ := GlobalTheory.T.exists_integralEnd_of_ladic_action_limit C V O dd Y 0 _ (rawOne Y) rfl rfl rfl s hs
  simp only [← hL] at hM hM'
  have hst : (V.l : O) ∣ ε * star ε - star ε := by
    obtain ⟨y, hy⟩ := hP (1 - star ε) fun a => by
      have := h1 (a + p.hd)
      unfold VF.MM at this ⊢
      rw [map_sub, map_one, p.em_conj, ← V.v.map_neg, neg_sub]
      exact this
    refine ⟨-star y, ?_⟩
    have h2 := congrArg star hy
    simp only [star_mul', star_sub, star_one, star_star, star_natCast] at h2
    linear_combination -h2
  refine ⟨M, M', e1, e2, fun c => ?_, fun c => ?_, fun v => ?_, fun v => ?_⟩
  · exact IsLim.eig L (a := s) hM (p.em (p.ty0 c)) _ (hsl _) (p.e_int c) fun x => by rw [hL, p.e_eig]
  · refine IsLim.eig L (a := fun n => star (s n)) hM' (p.em (p.ty0 c)) _ ?_ (p.e_int c) fun x => by
      rw [hL, p.e_eig]
    simp only [p.em_conj]
    exact hsl _
  · rw [← hb]
    refine IsLim.absorb L hLi (a := s) (e := fun n => ε ^ (V.l ^ n)) hM hE (fun n => ?_) v
    obtain ⟨z, hz⟩ := hsd n
    show (V.l : O) ^ n ∣ ε ^ (V.l ^ n) * s n - s n
    rw [hz, ← mul_assoc, ← sub_mul]
    exact (idem_lift h0 n).mul_right _
  · rw [← hb]
    refine IsLim.absorb L hLi (a := fun n => star (s n)) (e := fun n => ε ^ (V.l ^ n)) hM' hE (fun n => ?_) v
    obtain ⟨z, hz⟩ := hsd n
    show (V.l : O) ^ n ∣ ε ^ (V.l ^ n) * star (s n) - star (s n)
    rw [hz, star_mul', star_pow, ← mul_assoc, ← sub_mul, ← mul_pow]
    exact ((pow_dvd_pow _ (Nat.le_succ n)).trans (dvd_sub_pow_of_dvd_sub hst n)).mul_right _
end GlobalTheory.ProjSelf
