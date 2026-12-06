-- Prove2me | solution 2 for GlobalTheory.ThetaNeZero.exists_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:20:19.493794+00:00
-- url     : https://prove2.me/submissions/26c4fb2e-ace1-4d56-a350-80162e6a2bd4

import Mathlib
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_0d.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContDiffOfDifferentiableFd
import Definitions.hex_bf.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_L2NormFundamentalDomain
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_f4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockHxDifferentiable
import Definitions.hex_8f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaValueStandardLatticeEqClassicalThetaStatement
import Definitions.hex_cc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTorusOfSelfD
import Definitions.hex_3b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIntegralHarmonicNeZeroAndIsHomogeneous
import Definitions.hex_a9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaRuleExistsAndEval
import Definitions.hex_1a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAnalyticDataUnitFrameFramedPointStatement
import Definitions.hex_09.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaFunctionIsogenyRestrictionStatement
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_c9.hex_22.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemPerGrpOfIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_6c.hex_56.Thm_GlobalTheory_SemicharIndep_smul_mem
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.ThetaNeZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {r : ℕ}
namespace GlobalTheory.ThetaNeZero
theorem _root_.solution (l : Geo.Tor.Level H) (L : Lt E r) (mk : Dw.La →ₗ[𝓞 E] (Fin r → E)) (hm : ∀ a, mk a ∈ L)
    (a : Dw.La) (ha : a ∈ Mfr l • (⊤ : Submodule (𝓞 E) Dw.La)) :
    ∃ Y : Fin r → E, Y - ((l.M : E)⁻¹) • mk a ∈ L ∧ ∀ s ∈ l.Mb ^ 2, ∃ u ∈ L, s • Y = (2 * l.M) • u := by
  have hM : (l.M : E) ≠ 0 := Nat.cast_ne_zero.2 (by have := l.three_le; omega)
  have hp : l.Mb * Mfr l = Ideal.span {(l.M : 𝓞 E)} := l.prod
  have hMb : (l.M : 𝓞 E) ∈ l.Mb := (hp.ge.trans Ideal.mul_le_left) (Ideal.mem_span_singleton_self _)
  have hc : l.Mb ⊔ Mfr l ^ 2 = ⊤ := Ideal.sup_pow_eq_top l.coprime
  obtain ⟨b, hb, t, ht, hbt⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 hc)
  obtain ⟨k, hk⟩ := l.odd
  have hs : (-(2 * (k : 𝓞 E)) * t) - 1 ∈ l.Mb := by
    have e : (-(2 * (k : 𝓞 E)) * t) - 1 = -b - (l.M : 𝓞 E) * t := by
      rw [hk]; push_cast; linear_combination hbt
    rw [e]
    exact sub_mem (neg_mem hb) (l.Mb.mul_mem_right t hMb)
  refine ⟨(-(2 * (k : 𝓞 E)) * t) • ((l.M : E)⁻¹) • mk a, ?_, fun s hs' => ?_⟩
  · have h1 : ((-(2 * (k : 𝓞 E)) * t) - 1) • a ∈ (l.Mb * Mfr l) • (⊤ : Submodule (𝓞 E) Dw.La) := by
      rw [mul_smul]
      exact Submodule.smul_mem_smul hs ha
    rw [hp, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h1
    obtain ⟨c, -, hc'⟩ := h1
    have h2 : ((-(2 * (k : 𝓞 E)) * t) - 1) • ((l.M : E)⁻¹ • mk a) = mk c := by
      rw [smul_comm, ← map_smul, ← hc', Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul E,
        smul_smul, inv_mul_cancel₀ hM, one_smul]
    rw [sub_smul, one_smul] at h2
    rw [h2]
    exact hm c
  · have h1 : s * t ∈ Ideal.span {(l.M : 𝓞 E) ^ 2} := by
      rw [← Ideal.span_singleton_pow, ← hp, mul_pow]
      exact Ideal.mul_mem_mul hs' ht
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 h1
    refine ⟨(-(k : 𝓞 E) * d) • mk a, L.smul_mem _ (hm a), ?_⟩
    have hd' : (d : E) * (l.M : E) ^ 2 = (s : E) * (t : E) := by exact_mod_cast congrArg (fun z : 𝓞 E => (z : E)) hd
    rw [← Nat.cast_smul_eq_nsmul E]
    change (s : E) • ((-(2 * (k : 𝓞 E)) * t : 𝓞 E) : E) • (l.M : E)⁻¹ • mk a =
      ((2 * l.M : ℕ) : E) • ((-(k : 𝓞 E) * d : 𝓞 E) : E) • mk a
    rw [smul_smul, smul_smul, smul_smul]
    congr 1
    have h3 : ((-(2 * (k : 𝓞 E)) * t : 𝓞 E) : E) = -(2 * (k : E)) * (t : E) := by
      change algebraMap (𝓞 E) E _ = _
      rw [map_mul, map_neg, map_mul, map_ofNat, map_natCast]
    rw [h3]
    push_cast
    field_simp
    linear_combination (k : E) * hd'
end GlobalTheory.ThetaNeZero
