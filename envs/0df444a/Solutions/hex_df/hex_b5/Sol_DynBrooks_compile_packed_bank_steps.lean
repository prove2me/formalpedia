-- Prove2me | solution 1 for DynBrooks.compile_packed_bank_steps
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:27:44.942593+00:00
-- url     : https://prove2.me/submissions/685f4f02-35ff-41ef-9ba9-23fc90524492
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_7e.hex_d3.Thm_DynBrooks_link_packed_bank_handlers
import Theorems.hex_57.hex_2d.Thm_DynBrooks_build_packed_bank_handlers
import Theorems.hex_23.hex_21.Thm_DynBrooks_packed_directory_store
import Theorems.hex_41.hex_40.Thm_DynBrooks_relocate_packed_page
import Theorems.hex_f5.hex_b7.Thm_DynBrooks_physical_tournament_repair
import Theorems.hex_c2.hex_00.Thm_DynBrooks_packed_directory_representation
import Theorems.hex_e8.hex_a0.Thm_DynBrooks_packed_tournament_mutations

open DynBrooks

theorem solution (hcmp : DynApproxIdx.Main.UnsignedCompareSpec)
    (hfetch : SparseFetchSpec) (L : BankProgram) (hdirect : L.direct) :
    ∃ (P : Program) (C : ℝ) (E w₀ : ℕ), 0 ≤ C ∧
      ∀ w : ℕ, w₀ ≤ w → Nonempty (BankStepEncoding L P E C w) := by
  obtain ⟨H⟩ := build_packed_bank_handlers hcmp hfetch packed_directory_store relocate_packed_page
    physical_tournament_repair packed_directory_representation packed_tournament_mutations L hdirect
  exact ⟨linkPackedBanks H,H.C,H.E,H.w₀,by linarith [H.factor],fun w hw =>
    link_packed_bank_handlers L hdirect H w hw⟩
