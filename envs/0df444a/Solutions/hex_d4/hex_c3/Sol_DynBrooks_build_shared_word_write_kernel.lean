-- Prove2me | solution 1 for DynBrooks.build_shared_word_write_kernel
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:38:27.035175+00:00
-- url     : https://prove2.me/submissions/2f09514d-7244-4b7d-b01c-42edc20ec4e4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_21.hex_5e.Thm_DynBrooks_dispatch_shared_bank_writes
import Theorems.hex_3b.hex_22.Thm_DynBrooks_build_changing_bank_writes
import Theorems.hex_1d.hex_4f.Thm_DynBrooks_refresh_raw_bank_page_minimum

open DynBrooks

theorem solution (hcmp : DynApproxIdx.Main.UnsignedCompareSpec) (hfetch : SparseFetchSpec)
    (hput : PackedPutSpec) (hmove : RelocatePageSpec) (hrepair : TournamentRepairRAMSpec)
    (hopen : PackedPageAllocationSpec) (hclose : PackedPageReclamationSpec)
    (hrows : SharedPageTournamentSpec) (hstorage : SharedBankStorageSpec)
    (hover : SharedBankOverwriteSpec) : ∀ R B, Nonempty (SharedWriteKernel R B) := by
  intro R B
  obtain ⟨H⟩ := build_changing_bank_writes hcmp hfetch hput hmove hrepair hopen hclose hrows hstorage
    refresh_raw_bank_page_minimum R B
  exact dispatch_shared_bank_writes hfetch hstorage hover R B H
