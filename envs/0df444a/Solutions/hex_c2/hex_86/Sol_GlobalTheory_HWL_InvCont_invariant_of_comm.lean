-- Prove2me | solution 1 for GlobalTheory.HWL.InvCont.invariant_of_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:36:32.45064+00:00
-- url     : https://prove2.me/submissions/b081c7f5-cc30-4d35-bc5b-78994e98fb3a

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDiscStatement
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_1e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeAlgebraMap
import Definitions.hex_22.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasisConvergingOpenDisc
import Theorems.hex_9d.hex_f8.Thm_GlobalTheory_HWL_InvCont_eq_mul_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.InvCont
variable {L : Type} [Field L] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.HWL.InvCont
theorem _root_.solution (γ g : L⟦X⟧ →ₐ[L] L⟦X⟧) (G H U : Matrix ι ι L⟦X⟧)
    (hU : ∀ c : ι → L⟦X⟧, G.mulVec (fun i => γ (c i)) = c →
      c = U.mulVec fun i => C (constantCoeff (c i)))
    (hU0 : U.map constantCoeff = 1) (hGU : G * U.map γ = U) (hH0 : H.map constantCoeff = 1)
    (hg : ∀ a, constantCoeff (g a) = constantCoeff a) (hc : ∀ a, γ (g a) = g (γ a))
    (hGH : G * H.map γ = H * G.map g) : H * U.map g = U := by
  have h1 : (U.map g).map γ = (U.map γ).map g := by ext1 i j; exact hc _
  have h2 : (U.map g).map constantCoeff = 1 := by rw [← hU0]; ext1 i j; exact hg _
  have h := eq_mul_const γ G U hU (H * U.map g) (by
    rw [Matrix.map_mul, ← mul_assoc, hGH, h1, mul_assoc, ← Matrix.map_mul, hGU])
  rwa [Matrix.map_mul, hH0, h2, one_mul, Matrix.map_one _ (map_zero _) (map_one _), mul_one] at h
end GlobalTheory.HWL.InvCont
