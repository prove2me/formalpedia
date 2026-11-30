-- Prove2me | solution 1 for PositivityTheory.RgUd.CellA.aDiag_conj_mem_unipB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:17:41.048772+00:00
-- url     : https://prove2.me/submissions/07da4a47-8550-4c84-90ed-281db3b491ca

import Mathlib
import Definitions.hex_10.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_LevZZero
import Definitions.hex_31.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_BlockIndexOfWeylShuffle
import Theorems.hex_0c.hex_ef.Thm_PositivityTheory_RgUd_CellA_aDiag_conj_apply
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.CompanionTheory.Rodier
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.CellA
variable {r m : ℕ}
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.CellA
theorem _root_.solution (N n : ℕ) (z : kˣ) {u : GL (Fin N) k} (hu : u ∈ unipB k (Fin N)) :
    aDiag k N n z * u * (aDiag k N n z)⁻¹ ∈ unipB k (Fin N) := by
  obtain ⟨h1, h2⟩ := (mem_unipB k).1 hu
  refine (mem_unipB k).2 ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [aDiag_conj_apply, h1 i j hij, mul_zero, zero_mul]
  · rw [aDiag_conj_apply, h2 i, mul_one]
    split_ifs
    · exact Units.mul_inv z
    · exact one_mul 1
end PositivityTheory.RgUd.CellA
