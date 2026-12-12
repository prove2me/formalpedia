-- Prove2me | Theorems.hex_35.hex_77.Thm_MindUploadingTheory_external_bit_boundary_threshold
-- name    : MindUploadingTheory.external_bit_boundary_threshold
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:46:40.743925+00:00
-- url     : https://prove2.me/theorems/35772b2e-cf18-5c2b-9b24-b5a3fb9456d4
-- title:
--   An external bit changes the least-cost feasible boundary
-- statement:
--   In the explicit uniform one-bit task, internal-only observation has risk one half and cost zero, whereas retaining the external bit has risk zero and cost one. Thus the internal-only boundary is optimal exactly when the allowed error is at least one half.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, 2026-11-30, C06-F3. Explicit model and conditions are stated in this proposal. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU

import Definitions.hex_c2.hex_37.Def_MUT_PreservationBoundary

namespace MindUploadingTheory

theorem external_bit_boundary_threshold (ε : ℝ) :
    mutBoundaryOptimal mutBinaryBoundary ε false ↔ (1 / 2 : ℝ) ≤ ε := by sorry

end MindUploadingTheory
