-- Prove2me | solution 1 for GlobalTheory.T.tendsto_sum_Icc_inv_add_mul_eq_pi_div_mul_cot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:54:20.93658+00:00
-- url     : https://prove2.me/submissions/2580f153-01b9-4911-962f-8d322b79bb41

import Mathlib
import Definitions.hex_db.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSumIccInvResidueCot
import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_17.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSumIccInvResidueCotStatement
import Theorems.hex_d1.hex_25.Thm_GlobalTheory_tendsto_sum_Icc_inv_residue_cot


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : ℕ) (z : ℂ) (r : ℕ), 0 < L → 0 < z.im → Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N:ℤ)) N, (z + r + n * L)⁻¹) atTop (𝓝 (π / L * Complex.cot (π * ((z + r) / L)))) := by
  first | exact @GlobalTheory.tendsto_sum_Icc_inv_residue_cot | exact GlobalTheory.tendsto_sum_Icc_inv_residue_cot | (intros; apply GlobalTheory.tendsto_sum_Icc_inv_residue_cot <;> assumption)
end _root_.GlobalTheory.T
