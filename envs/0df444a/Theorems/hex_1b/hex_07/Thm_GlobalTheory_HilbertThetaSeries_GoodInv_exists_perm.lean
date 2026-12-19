-- Prove2me | Theorems.hex_1b.hex_07.Thm_GlobalTheory_HilbertThetaSeries_GoodInv_exists_perm
-- name    : GlobalTheory.HilbertThetaSeries.GoodInv.exists_perm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T16:26:02.541727+00:00
-- url     : https://prove2.me/theorems/1b075074-1668-5f72-88e2-3bb289ae5d0e
-- title:
--   Good Inv: exists perm
-- statement:
--   The Good Inv construction uses the exists perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/IntegralTestFunctionFiniteFourierTransformOfOddP.lean#L52-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/IntegralTestFunctionFiniteFourierTransformOfOddP.lean#L52-L85

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_2d.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_IntMatrixIsometryPrimeOrderLatticeStability
import Definitions.hex_36.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_WeilIndexConstantCongruentOneModPrime
import Definitions.hex_5c.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_IsDelNeZeroCoprimeDenominatorsDifferentGenerator
import Definitions.hex_e2.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_NormSumFreeOrbitsLeInvPrime
import Definitions.hex_8f.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPosGramFormIntegralLatticeProperties
import Definitions.hex_ef.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_DualLatticeIndexEqDiscrPowMulDetPow
import Definitions.hex_76.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_IntegralTestFunctionFiniteFourierTransformOfOddP
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_b6.hex_9f.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_PF_exists_perm
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_23.hex_af.Thm_GlobalTheory_BoxDetUnique_exists_perm
import Theorems.hex_e3.hex_c6.Thm_GlobalTheory_ConjPermutes_exists_perm
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_79.hex_0c.Thm_GlobalTheory_GLm_ParCoset_exists_perm
import Theorems.hex_fc.hex_68.Thm_GlobalTheory_KaUnique_exists_perm
import Theorems.hex_09.hex_17.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_RankOneLeviIdentities_exists_perm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.GoodInv

theorem GlobalTheory.HilbertThetaSeries.GoodInv.exists_perm {V : Type} [AddCommGroup V] {A B : AddSubgroup V} {T : Finset V} (hT : IsReps A B T)
    (s : V →+ V) (hA : ∀ x, s x ∈ A ↔ x ∈ A) (hB : ∀ x ∈ B, s x ∈ B) :
    ∃ σ : V → V, (∀ x ∈ T, σ x ∈ T ∧ s x - σ x ∈ A) ∧ Set.BijOn σ T T ∧
      ∀ n : ℕ, ∀ x ∈ T, s^[n] x = x → σ^[n] x = x := by sorry
