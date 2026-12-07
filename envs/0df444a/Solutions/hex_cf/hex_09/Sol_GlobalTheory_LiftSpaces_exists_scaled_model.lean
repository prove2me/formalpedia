-- Prove2me | solution 1 for GlobalTheory.LiftSpaces.exists_scaled_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:20:30.027662+00:00
-- url     : https://prove2.me/submissions/471eca68-742a-4a35-987c-b0bd909da202

import Mathlib
import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTupleAlt
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_57.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftHilbertModelInjectiveContainsGoodFormsStatement
import Definitions.hex_25.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodIntegralFormsLatticeBaseLevelStatement
import Definitions.hex_30.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftDefiniteFormsEqUnitaryFormsClassSumPairingStatement
import Definitions.hex_a0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestKTypeRestrictionInjectiveOnMultiplicityStatement
import Definitions.hex_49.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodFormsNonisomorphicTypePartsInfEqBotStatement
import Definitions.hex_0f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLiftSpacesOverDefiniteForms
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_ac.hex_3b.Thm_PI_UnitaryGroupMassFormula_PhConvProj_SelfAdj_inner_map_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
noncomputable section
namespace GlobalTheory.LiftSpaces
theorem _root_.solution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (S : Submodule ℂ H) (n : ℕ) (hn : Module.finrank ℂ S = n) (a : ℝ) (ha : 0 < a) :
    ∃ E : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H, Function.Injective E ∧ LinearMap.range E = S ∧
      (∀ x, ‖E x‖ ^ 2 = a * ‖x‖ ^ 2) ∧ ∀ x x', ⟪E x, E x'⟫_ℂ = (a : ℂ) * ⟪x, x'⟫_ℂ := by
  let b := (stdOrthonormalBasis ℂ S).reindex (finCongr hn)
  let c : ℂ := ((Real.sqrt a : ℝ) : ℂ)
  have hc0 : c ≠ 0 := by
    show ((Real.sqrt a : ℝ) : ℂ) ≠ 0
    exact_mod_cast (Real.sqrt_pos.2 ha).ne'
  have hE : ∀ x, (c • (S.subtype ∘ₗ b.repr.symm.toLinearEquiv.toLinearMap)) x = c • ((b.repr.symm x : S) : H) :=
    fun x => rfl
  refine ⟨c • (S.subtype ∘ₗ b.repr.symm.toLinearEquiv.toLinearMap), ?_, ?_, ?_, ?_⟩
  · intro x x' h
    rw [hE, hE] at h
    exact b.repr.symm.injective (Subtype.ext (smul_right_injective H hc0 h))
  · rw [LinearMap.range_smul _ _ hc0, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
      Submodule.range_subtype]
  · intro x
    rw [hE, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      show ‖((b.repr.symm x : S) : H)‖ = ‖x‖ from b.repr.symm.norm_map x, mul_pow, Real.sq_sqrt ha.le]
  · intro x x'
    rw [hE, hE, inner_smul_left, inner_smul_right,
      show ⟪((b.repr.symm x : S) : H), ((b.repr.symm x' : S) : H)⟫_ℂ = ⟪x, x'⟫_ℂ from b.repr.symm.inner_map_map x x',
      ← mul_assoc]
    show (starRingEnd ℂ) ((Real.sqrt a : ℝ) : ℂ) * ((Real.sqrt a : ℝ) : ℂ) * _ = _
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt ha.le]
end GlobalTheory.LiftSpaces
