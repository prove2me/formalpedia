-- Prove2me | Theorems.hex_14.hex_0e.Thm_MindUploadingTheory_MUT_basis_broadcast_boundary
-- name    : MindUploadingTheory.MUT_basis_broadcast_boundary
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:39:41.591769+00:00
-- url     : https://prove2.me/theorems/140ea414-e8a1-51d0-bd7f-1005de4e3986
-- title:
--   B26-S2 — Exact scope of physical basis-label broadcasting
-- statement:
--   There is a genuine Kraus channel that copies the chosen basis label into two correlated systems. For a Hermitian observable M, this fixed channel preserves its expectation on both marginals for every density matrix if and only if M is diagonal in that basis. This is an auxiliary construction, not the limitation imposed on the capstone's channel search.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, B26 (2026-11-30), https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU/edit?tab=t.gpqqouiykl4 . Selected specification: all input density matrices, finitely many downstream task channels, and sharp effective input observables (2026-12-02).

import Definitions.hex_e2.hex_3d.Def_MUT_TaskBroadcasting
open scoped BigOperators Matrix ComplexOrder

namespace MindUploadingTheory
theorem MUT_basis_broadcast_boundary {I : Type} [Fintype I]
    [DecidableEq I] [Nonempty I] (M : Matrix I I ℂ) (hM : M.IsHermitian) :
    ∃ C : WildeQIT.QChannel I (I × I),
      (∀ X, C.apply X = MUT_basisBroadcast X) ∧
      ((∀ rho : Matrix I I ℂ, WildeQIT.IsDensityOperator rho →
        MUT_expectation M (WildeQIT.partialTraceRight (C.apply rho)) =
          MUT_expectation M rho ∧
        MUT_expectation M (WildeQIT.partialTraceLeft (C.apply rho)) =
          MUT_expectation M rho) ↔ MUT_diagonalObservable M) := by sorry
end MindUploadingTheory
