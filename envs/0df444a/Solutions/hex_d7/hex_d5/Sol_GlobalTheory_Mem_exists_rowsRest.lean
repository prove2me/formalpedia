-- Prove2me | solution 1 for GlobalTheory.Mem.exists_rowsRest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:54:40.639133+00:00
-- url     : https://prove2.me/submissions/56ed9f80-5488-4904-90aa-c636eebf52cd

import Mathlib
import Definitions.hex_89.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTuple
import Definitions.hex_77.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsPotential
import Definitions.hex_e2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColsRowsRestPos
import Theorems.hex_9c.hex_e1.Thm_GlobalTheory_Mem_RowsModel_exists_frame
import Theorems.hex_a9.hex_eb.Thm_GlobalTheory_Mem_RowsModel_mram_fd
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem
open Formalism.BasicNotions RowsModel
namespace GlobalTheory.Mem
theorem _root_.solution :
    ∀ (B : Base) (C : Cols B) (n : C.Tup → ℕ) (D : ℕ),
      (∀ u, Nonempty ((C.mem u).P.Mt ≃ₗ[ℂ] (Fin (n C.mu0) → ℂ))) →
      (∀ u μ, Nonempty ((C.PTw u μ).Mt ≃ₗ[ℂ] (Fin (n μ) → ℂ))) →
      (∀ u, ∀ φ ∈ (C.mem u).A.Mram, ∀ ψ ∈ (C.mem u).A.Mram,
        (C.fm u).ipC 0 ψ φ = starRingEnd ℂ ((C.fm u).ipC 0 φ ψ)) →
      (∀ u, ∀ φ ∈ (C.mem u).A.Mram, φ ≠ 0 → 0 < ((C.fm u).ipC 0 φ φ).re) →
      ∃ W : RowsRest B C, W.Drows = D ∧ W.D0 = D ∧ (∀ μ, Module.finrank ℂ (W.Amb μ) = n μ) ∧
        (∀ μ, W.eOp μ = LinearMap.id) ∧ ∀ μ j, Module.finrank ℂ (W.Mt μ j) = D := by
  intro B C n D h0 hT h1 h2
  have hf : ∀ u, ∃ e : Euc (C.mem u).A.du ≃ₗ[ℂ] (C.mem u).A.Mram,
      ∀ φ ψ, inner ℂ φ ψ = (C.fm u).ipC 0 (e φ).1 (e ψ).1 := fun u =>
    haveI := mram_fd C u
    exists_frame (ramCore C u (h1 u) (h2 u))
  choose eM heM using hf
  refine ⟨model C n D (fun u => (h0 u).some.trans (WithLp.linearEquiv 2 ℂ _).symm)
    (fun u μ => (hT u μ).some.trans (WithLp.linearEquiv 2 ℂ _).symm) eM heM, rfl, rfl, fun μ => ?_,
    fun _ => rfl, fun _ _ => ?_⟩
  · exact finrank_euclideanSpace_fin
  · exact finrank_euclideanSpace_fin
end GlobalTheory.Mem
