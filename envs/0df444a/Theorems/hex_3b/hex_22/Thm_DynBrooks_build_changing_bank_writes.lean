-- Prove2me | Theorems.hex_3b.hex_22.Thm_DynBrooks_build_changing_bank_writes
-- name    : DynBrooks.build_changing_bank_writes
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:36:40.174969+00:00
-- url     : https://prove2.me/theorems/3b22805b-80fb-511b-bfbd-d96f949181fd
-- title:
--   Implement raw support-changing sparse-bank insertion and erasure
-- statement:
--   Construct two relocatable finite ordinary word-RAM programs for one previously absent-to-present insertion and one present-to-absent deletion. Their key, old and new words and bank lane are already initialized and their mutual exclusion is supplied as a precondition. Update exact global and per-bank word counts, maintain the compact page directory and page-owned rows, and refresh the affected per-bank subtree minima. A verified 17-tick raw local-minimum routine, guarded page allocation, page relocation and reclamation, and logarithmic physical tournament repair are available. In-capacity executions have linear peak cell support and at most squared logarithmic time. Exceeding capacity on insertion may permanently stall.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Residual physical sparse-bank population changes after finite verified occupancy dispatch.

import Definitions.hex_18.hex_88.Def_DynBrooks_SharedWriteKernel
import Definitions.hex_01.hex_f1.Def_DynApproxIdx_Main_UnsignedCompare
import Definitions.hex_75.hex_85.Def_DynBrooks_PackedPageReclamation
import Definitions.hex_12.hex_b9.Def_DynBrooks_PackedPageAllocation
import Definitions.hex_1f.hex_13.Def_DynBrooks_SharedBankOverwrite
import Definitions.hex_ec.hex_5a.Def_DynBrooks_ChangingBankWrites
import Definitions.hex_fe.hex_34.Def_DynBrooks_RawBankPageMinimum

namespace DynBrooks

theorem build_changing_bank_writes (hcmp : DynApproxIdx.Main.UnsignedCompareSpec) (hfetch : SparseFetchSpec)
    (hput : PackedPutSpec) (hmove : RelocatePageSpec) (hrepair : TournamentRepairRAMSpec)
    (hopen : PackedPageAllocationSpec) (hclose : PackedPageReclamationSpec)
    (hrows : SharedPageTournamentSpec) (hstorage : SharedBankStorageSpec)
    (hminimum : RawBankPageMinimumSpec) : ∀ R B, Nonempty (ChangingBankWrites R B) := by sorry

end DynBrooks
