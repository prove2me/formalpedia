-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.EisT.gamma_le_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:08:32.959565+00:00
-- url     : https://prove2.me/submissions/d7f09ac6-268a-4872-8621-8486734b4d98

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_56.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitModularFormStatement
import Definitions.hex_25.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSlashValueAtInfty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane Filter Topology
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.EisT
open Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped Pointwise
namespace GlobalTheory.HeckeFamilyMatrices.EisT
theorem _root_.solution (N l : ℕ) : Gamma (N * l) ≤ Lev N l := by
  intro g hg
  rw [Gamma_mem] at hg
  obtain ⟨h1, h2, h3, h4⟩ := hg
  have cN : ∀ (x : ℤ) (y : ℤ), (x : ZMod (N * l)) = y → (x : ZMod N) = y := fun x y h => by
    simpa using congrArg (ZMod.castHom (dvd_mul_right N l) (ZMod N)) h
  have cl : ∀ (x : ℤ) (y : ℤ), (x : ZMod (N * l)) = y → (x : ZMod l) = y := fun x y h => by
    simpa using congrArg (ZMod.castHom (dvd_mul_left l N) (ZMod l)) h
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · rw [Gamma1_mem]
    exact ⟨by simpa using cN _ 1 (by simpa using h1), by simpa using cN _ 1 (by simpa using h4),
      by simpa using cN _ 0 (by simpa using h3)⟩
  · rw [Gamma0_mem]; simpa using cl _ 0 (by simpa using h3)
end GlobalTheory.HeckeFamilyMatrices.EisT
