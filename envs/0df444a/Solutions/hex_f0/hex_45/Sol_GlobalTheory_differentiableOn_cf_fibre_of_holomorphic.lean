-- Prove2me | solution 1 for GlobalTheory.differentiableOn_cf_fibre_of_holomorphic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:42:02.464137+00:00
-- url     : https://prove2.me/submissions/08e494a1-faae-4db5-afc4-fd8a4bf542c7

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_ee.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFourierCoeffFamily
import Theorems.hex_de.hex_1c.Thm_GlobalTheory_differentiableOn_setIntegral_of_holomorphic_of_continuousOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TauPeriod Complex
open scoped Real ContDiff
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ}
      {U : Set E} (a : Pt E g → ℂ), IsOpen U → DifferentiableOn ℂ a (cov U g) →
      ∀ n : Fin g → ℤ, DifferentiableOn ℂ (fun b => cf (fun z => a (b, z)) n) U := by
  intro E _ _ _ g U a hU hh n
  have key := differentiableOn_setIntegral_of_holomorphic_of_continuousOn (μ := volume)
    (V := ℂ)
    (F := fun (x : Fin g → ℝ) (b : E) => a (b, fun i => (x i : ℂ)) *
      cexp (-(2 * π * I) * ∑ i, (n i : ℂ) * (x i : ℂ)))
    hU (S := Set.Icc (0 : Fin g → ℝ) 1) (K := Set.Icc (0 : Fin g → ℝ) 1) isCompact_Icc
    subset_rfl measurableSet_Icc isCompact_Icc.measure_lt_top.ne ?_ ?_
  · exact key.1
  · have h1 : ContinuousOn (fun p : (Fin g → ℝ) × E => a (p.2, fun i => (p.1 i : ℂ)))
        (Set.Icc (0 : Fin g → ℝ) 1 ×ˢ U) := by
      refine hh.continuousOn.comp (f := fun p : (Fin g → ℝ) × E => (p.2, fun i => (p.1 i : ℂ)))
        (by fun_prop) ?_
      intro p hp
      exact ⟨hp.2, Set.mem_univ _⟩
    have h2 : Continuous (fun p : (Fin g → ℝ) × E =>
        cexp (-(2 * π * I) * ∑ i, (n i : ℂ) * (p.1 i : ℂ))) := by fun_prop
    exact h1.mul h2.continuousOn
  · intro x _
    have hm : DifferentiableOn ℂ (fun b : E => (b, fun i => (x i : ℂ))) U :=
      (differentiable_id.prodMk (differentiable_const _)).differentiableOn
    exact (hh.comp hm (fun b hb => ⟨hb, Set.mem_univ _⟩)).mul_const _
end GlobalTheory
