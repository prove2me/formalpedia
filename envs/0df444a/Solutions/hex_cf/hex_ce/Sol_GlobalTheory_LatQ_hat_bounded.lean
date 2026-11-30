-- Prove2me | solution 1 for GlobalTheory.LatQ.hat_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:40:20.526726+00:00
-- url     : https://prove2.me/submissions/d642d00d-5344-4fa1-bea4-4974914121ec

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_5e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffEisensteinSeriesTwistedQExpansionDoubleStatement
import Definitions.hex_4e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummableRegularizedEisensteinLatticeTermStatement
import Definitions.hex_ad.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LipschitzWeightOnePeriodicMeanZeroStatement
import Definitions.hex_b3.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LipschitzFormulaPeriodicWeightStatement
import Definitions.hex_23.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoAtTopOfCofinite
import Definitions.hex_1d.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RegularizedEisensteinLatticeSumQExpansion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.LatQ
namespace GlobalTheory.LatQ
theorem _root_.solution (L : ℕ) (φ : ZMod L → ℂ) : ∃ C : ℝ, ∀ x, ‖hat φ x‖ ≤ C := by
  refine ⟨∑ y ∈ Finset.range L, ‖φ (y : ZMod L)‖, fun x => ?_⟩
  unfold hat
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [norm_mul]
  have : ‖cexp (2 * π * Complex.I * ((y : ℂ) * (x : ℂ)) / (L : ℂ))‖ = 1 := by
    have h : (2 * π * Complex.I * ((y : ℂ) * (x : ℂ)) / (L : ℂ)) = ((2 * π * y * x / L : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  rw [this, mul_one]
end GlobalTheory.LatQ
