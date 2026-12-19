-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Dp.normIff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T01:57:31.042163+00:00
-- url     : https://prove2.me/submissions/eebaa7ec-7681-42de-ba05-83b2dbf104ed

import Definitions.hex_ad.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocalRepresentationL2
import Definitions.hex_0e.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_SplitEq
import Definitions.hex_98.hex_85.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_NormIff
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_93.hex_68.Thm_GlobalTheory_TracedComatrix_key
import Theorems.hex_a0.hex_c6.Thm_GroundTheory_Automorphic_AutomorphicForm_mem_centralCuspForms
import Theorems.hex_03.hex_3f.Thm_UpperTheory_V_KernelIndexFullLattice_splitEq_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open GlobalTheory.CuspRep (CuspSub GA Af Ad finGL locGL)
open UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Dp UpperTheory.V
namespace UpperTheory.ConvolutionTheory.Dp
theorem _root_.solution :
    UpperTheory.ConvolutionTheory.Dp.NormIff := by
  intro E _ _ _ n π
  constructor
  · intro h ψ hψ
    refine mem_centralCuspForms.2 fun s x => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact congrArg ψ.1 (Subsingleton.elim _ _)
    · have hc : ((n : ℝ) * Module.finrank ℚ E) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 hn.ne') (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
      have hs : (⟨Real.exp (n * Module.finrank ℚ E * (Real.log s.1 / (n * Module.finrank ℚ E))), Real.exp_pos _⟩ :
          {r : ℝ // 0 < r}) = s := Subtype.ext (by
        change Real.exp _ = s.1
        rw [mul_div_cancel₀ _ hc, Real.exp_log s.2])
      have e := UpperTheory.V.KernelIndexFullLattice.splitEq_holds E n (Real.log s.1 / (n * Module.finrank ℚ E))
      rw [hs] at e
      have key := h (Cm.ofCusp E n ψ) hψ (Real.log s.1 / (n * Module.finrank ℚ E)) x
      rw [e] at key
      exact key
  · intro h φ hφ t g
    have hφ' : φ ∈ (Cm.carrier π).map (Cm.ofCusp E n) := by
      rw [Cm.map_carrier]; exact hφ
    obtain ⟨ψ, hψ, rfl⟩ := hφ'
    rw [UpperTheory.V.KernelIndexFullLattice.splitEq_holds E n t]
    exact h hψ _ g
end UpperTheory.ConvolutionTheory.Dp
