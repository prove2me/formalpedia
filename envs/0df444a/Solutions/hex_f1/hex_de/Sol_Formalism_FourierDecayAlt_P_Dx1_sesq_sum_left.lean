-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.sesq_sum_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:46:48.345855+00:00
-- url     : https://prove2.me/submissions/1f76c46e-29b1-4d7a-9637-b0d0ce6f1d8a

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_4e.hex_15.Thm_Formalism_FourierDecayAlt_P_Dx1_sesq_zero_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Finset NumberField
open scoped ComplexConjugate Matrix ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.Dx1
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V] {U : Submodule ℂ V} {β : V → V → ℂ}
    (hS : P5.SesqOn U β) {ι : Type} (s : Finset ι) (a : ι → ℂ) (x : ι → V) (hx : ∀ i, x i ∈ U)
    {y : V} (hy : y ∈ U) : β (∑ i ∈ s, a i • x i) y = ∑ i ∈ s, a i * β (x i) y := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty]
    exact sesq_zero_left hS hy
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm (a i • x i),
      (hS _ (U.sum_mem fun j _ => U.smul_mem (a j) (hx j)) _ (hx i) y hy (a i)).1, ih]
    ring
end Formalism.FourierDecayAlt.P.Dx1
