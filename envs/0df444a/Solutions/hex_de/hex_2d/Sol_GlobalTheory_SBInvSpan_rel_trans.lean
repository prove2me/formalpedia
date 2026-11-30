-- Prove2me | solution 1 for GlobalTheory.SBInvSpan.rel_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:54:23.629326+00:00
-- url     : https://prove2.me/submissions/44795e76-e234-4e9b-b5f5-aec4216fe862

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlLattice
import Theorems.hex_47.hex_e1.Thm_GlobalTheory_SBInvSpan_int_add
import Theorems.hex_ef.hex_06.Thm_GlobalTheory_SBInvSpan_int_mul
import Theorems.hex_02.hex_83.Thm_GlobalTheory_SBInvSpan_int_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix
open Filter Topology GlobalTheory.SplitWeil GlobalTheory.SplitFlip
noncomputable section
open GlobalTheory GlobalTheory.SBInvSpan
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m p : Type} [Fintype m] [DecidableEq m]
namespace GlobalTheory.SBInvSpan
theorem _root_.solution {t c : k} (ht : t ∈ 𝒪[k]) {X Y Z : Matrix m p k} (h1 : Rel t c X Y) (h2 : Rel t c Y Z) :
    Rel t c X Z := by
  obtain ⟨A, B, hA, hB, rfl⟩ := h1
  obtain ⟨A', B', hA', hB', rfl⟩ := h2
  refine ⟨A + A' + t • (A' * A), B + t • (A' * B) + B', int_add (int_add hA hA') (int_smul ht (int_mul hA' hA)),
    int_add (int_add hB (int_smul ht (int_mul hA' hB))) hB', ?_⟩
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_add]
  module
end GlobalTheory.SBInvSpan
