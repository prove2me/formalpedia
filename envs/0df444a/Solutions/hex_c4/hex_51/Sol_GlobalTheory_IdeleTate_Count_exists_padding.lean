-- Prove2me | solution 1 for GlobalTheory.IdeleTate.Count.exists_padding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:04:57.61811+00:00
-- url     : https://prove2.me/submissions/b156b7ae-134c-49e5-af9d-7ea05baaeaed

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_b7.hex_d8.Def_ReciprocityTheory_Chebotarev_EulerSum
import Definitions.hex_ac.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCosetRepresentativesSummable
import Theorems.hex_a4.hex_b4.Thm_GlobalTheory_IdeleTate_Count_valued_absNorm_lt_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_0c.hex_0d.Thm_GlobalTheory_Doubling_absE_ideleAt
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_78.hex_a9.Thm_GlobalTheory_IdeleTate_absE_eq
import Theorems.hex_1e.hex_43.Thm_GlobalTheory_IdeleTate_absInf_eq_one
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_10.hex_2c.Thm_GlobalTheory_Mem_WildChar_one_lt_absNorm
import Theorems.hex_d5.hex_7a.Thm_GlobalTheory_Mem_WildChar_valued_absNorm_lt_one
import Theorems.hex_cb.hex_df.Thm_GlobalTheory_NsmulIntegersMembership_valued_absNorm_lt_one
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IdeleTate GlobalTheory.IdeleTate.Count
open GlobalTheory.Doubling GlobalTheory.IdeleDecay
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (F E)
namespace GlobalTheory.IdeleTate.Count
theorem _root_.solution : ∃ p : (AE F E)ˣ, (∀ w, unitInf F E w p = 1) ∧ absFin F E p < 1 := by
  haveI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 F)
  let v : HeightOneSpectrum (𝓞 F) := ⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField F)⟩
  have hp : (Ideal.absNorm v.asIdeal : Fv F v) ≠ 0 := by
    rw [← map_natCast (algebraMap F (Fv F v)), map_ne_zero]
    exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)).ne'
  let a : (Fv F v ⊗[F] E)ˣ := Units.map (algebraMap (Fv F v) (Fv F v ⊗[F] E)).toMonoidHom (Units.mk0 _ hp)
  refine ⟨ideleAt F E v a, fun w => unitInf_ideleAt w v a, ?_⟩
  have h1 := absE_ideleAt v a
  rw [absE_eq, absInf_eq_one fun w => unitInf_ideleAt w v a, one_mul] at h1
  rw [h1, absEv_algebraMap]
  refine pow_lt_one₀ zero_le ?_ Module.finrank_pos.ne'
  exact_mod_cast Valued.toNormedField.norm_lt_one_iff.2 (valued_absNorm_lt_one v)
end GlobalTheory.IdeleTate.Count
