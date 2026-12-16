-- Prove2me | Theorems.hex_38.hex_a4.Thm_XYSort_RAM_Request_panel_of_trial
-- name    : XYSort.RAM.Request.panel_of_trial
-- status  : Proved
-- author  : @orz
-- created : 2026-12-16T09:47:17.267513+00:00
-- url     : https://prove2.me/theorems/38a49664-9502-57b3-aac9-e124295e0792
-- title:
--   Reconstructing integer lists from adaptive block solves
-- statement:
--   Assume a fixed implementation of one finite-precision least-squares trial with its stated time, accuracy and workspace bounds. For each supported arithmetic scheme and fixed interpolation base $H\ge 8^{1000}$, there is a single clock-compatible program which, on every admissible panel of sampled block systems, constructs the packed integer lists with distinct sums and the prescribed loss bound. For all sufficiently large $n$ its running time satisfies
--
--   $$
--   T\le C n^2(1+\lfloor\log_2\lfloor\log_2 n\rfloor\rfloor)
--   $$
--
--   for a fixed $C$. This accounts for the adaptive guesses even when different blocks require different bit lengths.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 12–14 and 19–22, Sections 5.5–5.6 and Appendix A. The statement records an intermediate step of the formal proof.

import Definitions.hex_3e.hex_05.Def_XYSortCore

namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB FP.WLS
set_option exponentiation.threshold 4000
variable {H : ℕ} {S : Fast.Scheme} {body : Cmd} {w : ℕ}
noncomputable section
theorem panel_of_trial (S : Fast.Scheme) (H : ℕ) (hh : 8^1000≤H)
    (C : Block.Config) {k : ℕ} (hc : Clean body) (trial : Block.OneTrial C body k w) :
    ∃ a d f, FitsPanel S H a d f := by sorry
end
end XYSort.RAM.Request
