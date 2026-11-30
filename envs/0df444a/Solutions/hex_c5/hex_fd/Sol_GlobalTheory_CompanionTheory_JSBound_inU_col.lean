-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSBound.inU_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:57:39.24671+00:00
-- url     : https://prove2.me/submissions/25ef7a6e-5792-4363-a789-329fae4d5cde

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_c2.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnMirabolicHolds
import Theorems.hex_dd.hex_4b.Thm_GlobalTheory_CompanionTheory_JSBound_cM_apply_neg
import Theorems.hex_b6.hex_12.Thm_GlobalTheory_CompanionTheory_JSBound_col_coe
import Theorems.hex_7d.hex_d7.Thm_GlobalTheory_CompanionTheory_JSBound_col_upper
import Theorems.hex_72.hex_8c.Thm_GlobalTheory_CompanionTheory_JSBound_col_diag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Iwasawa PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GlobalTheory.CompanionTheory.JSBound
theorem _root_.solution (k : ℕ) (x : Fin (k + 1) → F) : inU k (col n k x) := by
  unfold inU
  refine ⟨?_, fun i j hj => ?_⟩
  · show ((col n k x : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).IsUpperTriangular ∧
      ∀ i, ((col n k x : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i i = 1
    rw [col_coe]
    exact ⟨fun i j hij => col_upper k x hij, fun i => col_diag k x i⟩
  · rw [col_coe, Matrix.add_apply, cM_apply_neg k x (fun h => by obtain ⟨h1, h2⟩ := h; omega),
      add_zero]
end GlobalTheory.CompanionTheory.JSBound
