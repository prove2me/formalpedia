-- Prove2me | solution 1 for GlobalTheory.T.matrixRowSubstitutionPoly_eq_eval_genericRowSubstitution
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:18:11.214076+00:00
-- url     : https://prove2.me/submissions/a09628f4-a270-437a-9bdf-aa7e86fbc581

import Mathlib
import Definitions.hex_ba.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRowSubstitutionPolyEqEvalGenericRowSubstit
import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_93.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRowSubstitutionPolyEqEvalGenericRowSubstitStatement
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_b7.hex_4a.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_prod
import Theorems.hex_b9.hex_7f.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_prod
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_5d.hex_b5.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_prod
import Theorems.hex_64.hex_c8.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_prod
import Theorems.hex_3c.hex_75.Thm_Formalism_MainNotions_ExistsIdealDenominator_Per_prod
import Theorems.hex_83.hex_d4.Thm_Formalism_MainNotions_PlaneGram_CostOK_prod
import Theorems.hex_30.hex_2c.Thm_Formalism_MainNotions_PlaneGram_Slope_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.GenCoef
set_option maxHeartbeats 1000000

theorem solution : ∀ (O : Type) [CommRing O] (N : ℕ) (R : Type) [CommRing R] [Algebra O R] (Y : Matrix (Fin N) (Fin N) R) (f : MvPolynomial (Fin N × Fin N) O), rowSubst O N R Y f = ∑ m ∈ (GlobalTheory.HighWt.genSub O N f).support, (m.prod fun v k => Y v.1 v.2 ^ k) • MvPolynomial.map (algebraMap O R) ((GlobalTheory.HighWt.genSub O N f).coeff m) := by
  intro O _ N R _ _ Y f
  have hX : ∀ v : Fin N × Fin N,
      MvPolynomial.eval₂ (MvPolynomial.map (algebraMap O R))
          (fun w : Fin N × Fin N => MvPolynomial.C (Y w.1 w.2))
          (∑ b : Fin N, MvPolynomial.X (v.1, b) * MvPolynomial.C (MvPolynomial.X (b, v.2))) =
        ∑ b : Fin N, MvPolynomial.C (Y v.1 b) * MvPolynomial.X (b, v.2) := by
    intro v
    rw [MvPolynomial.eval₂_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C, MvPolynomial.map_X]
  have key :
      (MvPolynomial.eval₂Hom (MvPolynomial.map (algebraMap O R))
          (fun w : Fin N × Fin N => MvPolynomial.C (Y w.1 w.2))).comp
        ((MvPolynomial.aeval (fun v : Fin N × Fin N =>
            ∑ b : Fin N, MvPolynomial.X (v.1, b) * MvPolynomial.C (MvPolynomial.X (b, v.2))) :
          MvPolynomial (Fin N × Fin N) O →ₐ[O]
            MvPolynomial (Fin N × Fin N) (MvPolynomial (Fin N × Fin N) O)) :
          MvPolynomial (Fin N × Fin N) O →+* MvPolynomial (Fin N × Fin N) (MvPolynomial (Fin N × Fin N) O)) =
      ((GlobalTheory.GenCoef.rowSubst O N R Y : MvPolynomial (Fin N × Fin N) O →ₐ[O] MvPolynomial (Fin N × Fin N) R) :
        MvPolynomial (Fin N × Fin N) O →+* MvPolynomial (Fin N × Fin N) R) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, RingHom.coe_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      unfold GlobalTheory.GenCoef.rowSubst
      rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.map_C, Algebra.algebraMap_self,
        RingHom.id_apply, MvPolynomial.algebraMap_apply]
    · intro v
      rw [RingHom.comp_apply, RingHom.coe_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
        MvPolynomial.coe_eval₂Hom, hX]
      unfold GlobalTheory.GenCoef.rowSubst
      rw [MvPolynomial.aeval_X]
  have h2 : GlobalTheory.GenCoef.rowSubst O N R Y f =
      MvPolynomial.eval₂ (MvPolynomial.map (algebraMap O R))
        (fun w : Fin N × Fin N => MvPolynomial.C (Y w.1 w.2)) (GlobalTheory.HighWt.genSub O N f) := by
    have h1 := RingHom.congr_fun key f
    rw [RingHom.comp_apply, RingHom.coe_coe, RingHom.coe_coe, MvPolynomial.coe_eval₂Hom] at h1
    rw [← h1]
    rfl
  rw [h2, MvPolynomial.eval₂_eq]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.smul_eq_C_mul, Finsupp.prod, _root_.map_prod, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [_root_.map_pow]
