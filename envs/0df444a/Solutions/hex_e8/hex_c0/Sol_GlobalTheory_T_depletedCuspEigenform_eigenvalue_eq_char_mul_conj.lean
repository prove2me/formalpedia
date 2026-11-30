-- Prove2me | solution 1 for GlobalTheory.T.depletedCuspEigenform_eigenvalue_eq_char_mul_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:19:23.151918+00:00
-- url     : https://prove2.me/submissions/56e470d7-5941-4870-9dd8-9f476ed1c019

import Mathlib
import Definitions.hex_1d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepletedCuspEigenformEigenvalueEqCharMulConj
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_59.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepletedCuspEigenformEigenvalueEqCharMulConjStatement
import Theorems.hex_6f.hex_a5.Thm_GlobalTheory_EisMReal_eig_conj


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
theorem _root_.solution : ∀ (k N q : ℕ) (χ : DirichletCharacter ℂ N) (g : ℕ → ℂ), 1 ≤ k → 0 < N → Prim k N χ g → q.Prime → ¬ q ∣ N → g q = ch χ q * conj (g q) := by
  first | exact @GlobalTheory.EisMReal.eig_conj | exact GlobalTheory.EisMReal.eig_conj | (intros; apply GlobalTheory.EisMReal.eig_conj <;> assumption)
end _root_.GlobalTheory.T
