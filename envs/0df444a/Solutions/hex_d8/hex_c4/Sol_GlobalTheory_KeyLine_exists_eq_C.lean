-- Prove2me | solution 1 for GlobalTheory.KeyLine.exists_eq_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:10:16.432557+00:00
-- url     : https://prove2.me/submissions/89045a0b-0892-4ed5-855a-29b421d14f8a

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyViaIsPullback
import Definitions.hex_69.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantBaseChangeStatement
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantFromIntersectionUniqueStatement
import Definitions.hex_26.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtensionStatement
import Definitions.hex_e7.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsUnitKoszulInvariantOfFiniteClosedFibreZerosStatement
import Definitions.hex_a8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusOfVia
import Theorems.hex_af.hex_8e.Thm_GlobalTheory_KeyLine_exists_localRing
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_da.hex_b4.Thm_GlobalTheory_DiscrJacobian_der_tmul
import Theorems.hex_db.hex_2e.Thm_GlobalTheory_DiscrJacobian_mu_tmul
import Theorems.hex_6a.hex_94.Thm_GlobalTheory_DiscrJacobian_pairing_tmul
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_da.hex_5e.Thm_ReciprocityTheory_PGsh_exists_root
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.DiscrJacobian.der_tmul
attribute [local simp] GlobalTheory.DiscrJacobian.mu_tmul
attribute [local simp] GlobalTheory.DiscrJacobian.pairing_tmul
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
open Polynomial TensorProduct
open GlobalTheory GlobalTheory.KeyLine
namespace GlobalTheory.KeyLine
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] (c : RatFunc K) (hc : c ≠ 0)
    (h : ∀ (a : K) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ψ : K[X] →+* O) (r : O →+* K)
      (g : O →+* RatFunc K), r.comp ψ = evalRingHom a → RingHom.ker r = IsLocalRing.maximalIdeal O →
      g.comp ψ = algebraMap K[X] (RatFunc K) → Function.Injective g → ∀ (u : O) (e : ℤ), e ≠ 0 → c ^ e = g u → IsUnit u) :
    ∃ k : K, c = algebraMap K[X] (RatFunc K) (C k) := by
  have hq := c.denom_ne_zero
  have hp := RatFunc.num_ne_zero hc
  have key : ∀ (a : K) (p q : K[X]) (e : ℤ), e ≠ 0 → q.eval a ≠ 0 →
      c ^ e = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q → p.eval a ≠ 0 := by
    intro a p q e he hqa hce
    obtain ⟨O, _, _, _, ψ, r, g, hr, hk, hg, hi⟩ := exists_localRing K a
    have hr' : ∀ p, r (ψ p) = p.eval a := fun p => RingHom.congr_fun hr p
    have hg' : ∀ p, g (ψ p) = algebraMap K[X] (RatFunc K) p := fun p => RingHom.congr_fun hg p
    have hu : IsUnit (ψ q) := by
      by_contra hn
      have : ψ q ∈ RingHom.ker r := hk ▸ hn
      exact hqa ((hr' q).symm.trans this)
    obtain ⟨v, hv⟩ := hu
    have := h a O ψ r g hr hk hg hi (ψ p * v⁻¹.val) e he (by
      rw [hce, map_mul, map_units_inv, hv, hg', hg', div_eq_mul_inv])
    have := (isUnit_of_mul_isUnit_left this).map r
    rw [hr'] at this
    exact this.ne_zero
  have hboth : ∀ a : K, c.num.eval a ≠ 0 ∧ c.denom.eval a ≠ 0 := by
    intro a
    have h₁ := key a c.num c.denom 1 one_ne_zero
    have h₂ := key a c.denom c.num (-1) (by norm_num)
    rw [zpow_one, c.num_div_denom] at h₁
    rw [zpow_neg_one, ← inv_div, c.num_div_denom] at h₂
    obtain ⟨u, v, huv⟩ := c.isCoprime_num_denom
    have e := congrArg (eval a) huv
    rw [eval_add, eval_mul, eval_mul, eval_one] at e
    by_cases hd : c.denom.eval a = 0
    · have hn : c.num.eval a ≠ 0 := fun hn => by simp [hn, hd] at e
      exact absurd hd (h₂ hn rfl)
    · exact ⟨h₁ hd rfl, hd⟩
  have hconst : ∀ p : K[X], (∀ a, p.eval a ≠ 0) → ∃ k, p = C k := fun p hp => by
    by_cases hd : p.degree = 0
    · exact ⟨_, eq_C_of_degree_eq_zero hd⟩
    · obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p hd
      exact absurd ha (hp a)
  obtain ⟨k, hk⟩ := hconst _ fun a => (hboth a).1
  obtain ⟨k', hk'⟩ := hconst _ fun a => (hboth a).2
  refine ⟨k / k', ?_⟩
  rw [← c.num_div_denom, hk, hk', RatFunc.algebraMap_C, RatFunc.algebraMap_C, RatFunc.algebraMap_C, map_div₀]
end GlobalTheory.KeyLine
