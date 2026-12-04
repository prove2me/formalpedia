-- Prove2me | solution 1 for Formalism.L2.Ker.xv_other
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:14:53.11958+00:00
-- url     : https://prove2.me/submissions/4eb39f59-93e8-4c77-8d86-d41e264d06bb

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_bb.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_TwistValueAtUniformizer
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_28.hex_be.Thm_Formalism_L2_Ker_qu_eps_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.Ker
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (P' : HeightOneSpectrum (𝓞 E)) (b : 𝓞 E)
    (h : P'.asIdeal.under (𝓞 F) = v.asIdeal → b - 1 ∈ P'.asIdeal) : xvY v b - 1 ∈ P'.asIdeal.map (toRInt F E) := by
  have e : xvY v b - 1 = toRInt F E (b - 1) * quE E v := by
    unfold xvY
    rw [map_sub, map_one]; ring
  rw [e]
  by_cases hP' : P'.asIdeal.under (𝓞 F) = v.asIdeal
  · exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (h hP'))
  · refine Ideal.mul_mem_left _ _ ?_
    have hex : ∃ a : 𝓞 F, algebraMap (𝓞 F) (𝓞 E) a ∈ P'.asIdeal ∧ a ∉ v.asIdeal := by
      by_contra hcon
      push Not at hcon
      apply hP'
      have hle : P'.asIdeal.under (𝓞 F) ≤ v.asIdeal := fun a ha => hcon a ha
      have hbot : P'.asIdeal.under (𝓞 F) ≠ ⊥ := Ideal.under_ne_bot (𝓞 F) P'.ne_bot
      have hpr : (P'.asIdeal.under (𝓞 F)).IsPrime := inferInstance
      exact (hpr.isMaximal hbot).eq_of_le v.isPrime.ne_top hle
    obtain ⟨a, ha1, ha2⟩ := hex
    exact qu_eps_mem v _ a ha1 ha2
end Formalism.L2.Ker
