-- Prove2me | solution 2 for Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.exists_nat_smul_mem_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:28:04.672836+00:00
-- url     : https://prove2.me/submissions/25e5c154-27ee-45f1-8f5b-077f45276e78

import Definitions.hex_99.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_LatticeVectorsBoundedBelow
import Definitions.hex_1c.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_MemIntegersOfMemIntAd
import Theorems.hex_e3.hex_5d.Thm_Formalism_L2_SG_Pf_Tau_TraceIntegralityAlt_exists_nat_mul_mem
import Theorems.hex_99.hex_03.Thm_Formalism_L2_SG_Pf_Tau_TraceIntegralityAlt_natCast_smul_mem
import Theorems.hex_b9.hex_f4.Thm_Formalism_FourierDecayAlt_P_S6x5_exists_nat_mul_mem
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt
variable (I : Formalism.MainNotions.S.AutInst)
namespace Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt
theorem _root_.solution (v : Fin I.n → I.E) : ∃ d : ℕ, 1 ≤ d ∧ (d : I.E) • v ∈ I.L := by
  have hv : v ∈ Submodule.span I.E (I.L : Set (Fin I.n → I.E)) := by rw [I.L_span]; trivial
  induction hv using Submodule.span_induction with
  | mem w hw => exact ⟨1, le_rfl, by rw [Nat.cast_one, one_smul]; exact hw⟩
  | zero => exact ⟨1, le_rfl, by rw [smul_zero]; exact zero_mem _⟩
  | add w w' _ _ hw hw' =>
    obtain ⟨d₁, hd₁, h₁⟩ := hw
    obtain ⟨d₂, hd₂, h₂⟩ := hw'
    refine ⟨d₂ * d₁, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    rw [smul_add, Nat.cast_mul, mul_smul, mul_comm, mul_smul]
    exact add_mem (natCast_smul_mem I _ h₁) (natCast_smul_mem I _ h₂)
  | smul c w _ hw =>
    obtain ⟨d, hd, h⟩ := hw
    obtain ⟨d', hd', a, ha⟩ := exists_nat_mul_mem c
    refine ⟨d' * d, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    have : ((d' * d : ℕ) : I.E) • (c • w) = (algebraMap (𝓞 I.E) I.E a) • ((d : I.E) • w) := by
      rw [ha, smul_smul, smul_smul]
      congr 1
      push_cast
      ring
    rw [this, algebraMap_smul]
    exact I.L.smul_mem a h
end Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt
