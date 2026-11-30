-- Prove2me | solution 1 for GlobalTheory.MaxCuspCheck.exists_expo_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:37:39.726366+00:00
-- url     : https://prove2.me/submissions/fc26d20b-a7f5-4cfd-8ab5-ac893745c7ad

import Mathlib
import Definitions.hex_1e.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HermitianMatrixRealizesCuspCoords
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MaxCuspKilledCoefficientEqZero
import Definitions.hex_a6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MaxCuspMemCuspFormsOfKilledCoefZero
import Definitions.hex_30.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ArithmeticGroupCuspCentreLattice
import Definitions.hex_da.hex_3f.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_TransvMemZGam
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_d8.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bExpHolds
import Definitions.hex_ef.hex_8e.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsExpoScalar
import Theorems.hex_43.hex_4c.Thm_GlobalTheory_MaxCuspCheck_basis_exists
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_c4.hex_82.Thm_Formalism_L2_Pj_FJ_zBas_skew
import Theorems.hex_1f.hex_fb.Thm_GlobalTheory_FJCuspCheck_pair_real
import Theorems.hex_25.hex_79.Thm_GlobalTheory_HermExpo_sum_re_eq_trace
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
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
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj.FJ Formalism.L2.Pj.QAt
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.MaxCuspCheck
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r ρ : ℕ}
namespace GlobalTheory.MaxCuspCheck
theorem _root_.solution (X : Data E r) (cu : CuspFD X ρ) :
    ∃ n : ℕ, 0 < n ∧ IsExpoFD X cu ((n : E) • (1 : Matrix (Fin ρ) (Fin ρ) E)) := by
  have h1 : IsHermE (1 : Matrix (Fin ρ) (Fin ρ) E) := fun a b => by
    by_cases h : a = b
    · subst h; simp [cc]
    · simp [cc, Matrix.one_apply, h, Ne.symm h]
  have hq' : ∀ k, ∃ q : ℚ, phZ X cu 1 k = q := fun k => by
    have hr := GlobalTheory.FJCuspCheck.pair_real X 1 (zBas X cu k) h1
      (zBas_skew X cu (basis_exists X cu) k)
    set y := Matrix.trace ((1 : Matrix (Fin ρ) (Fin ρ) E).transpose * zBas X cu k) / (X.κ0 / 2)
    refine ⟨Algebra.trace ℚ E (y / 2), ?_⟩
    rw [← GlobalTheory.HermExpo.sum_re_eq_trace X]
    have : y / 2 + cc (y / 2) = y := by
      unfold cc at hr ⊢
      rw [map_div₀, hr, map_ofNat]; ring
    rw [this]
    rfl
  choose q hq'' using hq'
  refine ⟨∏ k, (q k).den, Finset.prod_pos fun k _ => (q k).den_pos, fun a b => ?_, fun k => ?_⟩
  · have := h1 a b
    unfold cc at this ⊢
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast, this]
  · have e : ∀ n : ℕ, phZ X cu ((n : E) • (1 : Matrix (Fin ρ) (Fin ρ) E)) k = n * phZ X cu 1 k := by
      intro n
      simp only [phZ, prE, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Finset.mul_sum, mul_div_assoc, map_mul, map_natCast]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp
    obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem (fun k => (q k).den) (Finset.mem_univ k)
    refine ⟨d * (q k).num, ?_⟩
    have hk : ((q k : ℚ) : ℝ) * ((q k).den : ℝ) = ((q k).num : ℝ) := by
      exact_mod_cast Rat.mul_den_eq_num (q k)
    rw [e, hq'', hd]
    push_cast
    rw [← hk]
    ring
end GlobalTheory.MaxCuspCheck
