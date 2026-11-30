-- Prove2me | solution 1 for GlobalTheory.IntRowLattice.exists_iff_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:36:47.111474+00:00
-- url     : https://prove2.me/submissions/3e234d10-1aab-441d-bd4b-61d1cbb1b720

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_3b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlNormalForm
import Theorems.hex_18.hex_82.Thm_GlobalTheory_IntRowLattice_sum_gens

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
noncomputable section
open GlobalTheory GlobalTheory.IntRowLattice
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.IntRowLattice
theorem _root_.solution {n d : ℕ} (X : Matrix (Fin n) (Fin d) k) (c : k) (Y : Matrix (Fin n) (Fin d) k) :
    (∃ (A : Matrix (Fin n) (Fin n) k) (B : Matrix (Fin n) (Fin d) k), (∀ i j, A i j ∈ 𝒪[k]) ∧
      (∀ i j, B i j ∈ 𝒪[k]) ∧ Y = A * X + c • B) ↔ ∀ i, Y i ∈ rowLat X c := by
  constructor
  · rintro ⟨A, B, hA, hB, rfl⟩ i
    rw [rowLat, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨Sum.elim (fun l => ⟨A i l, hA i l⟩) (fun j => ⟨B i j, hB i j⟩), ?_⟩
    ext j
    rw [sum_gens]
    simp [Matrix.mul_apply]
  · intro h
    choose f hf using fun i => (Submodule.mem_span_range_iff_exists_fun 𝒪[k]).1 (h i)
    refine ⟨Matrix.of fun i l => f i (Sum.inl l), Matrix.of fun i j => f i (Sum.inr j), fun i l => (f i _).2,
      fun i j => (f i _).2, ?_⟩
    ext i j
    rw [← hf i, sum_gens]
    simp [Matrix.mul_apply]
end GlobalTheory.IntRowLattice
