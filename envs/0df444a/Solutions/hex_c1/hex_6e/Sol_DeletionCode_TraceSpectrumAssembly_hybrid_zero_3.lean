-- Prove2me | solution 3 for DeletionCode.TraceSpectrumAssembly.hybrid_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:28:40.327577+00:00
-- url     : https://prove2.me/submissions/6686576d-390e-4bc5-9e2b-c30d433a16cc

import Definitions.hex_a1.hex_ca.Def_DeletionCode_TraceEditData
import Definitions.hex_4d.hex_05.Def_DeletionCode_TraceMatchedSuffix
import Definitions.hex_6a.hex_d8.Def_DeletionCode_SpectrumPrefixChange
import Definitions.hex_db.hex_84.Def_DeletionCode_TraceSpectrumAssembly
set_option autoImplicit true
open DeletionCode DeletionCode.TraceSpectrumAssembly
open AlignmentTrace FiniteConflictGraph TraceEditData SignedSupport
open SpectrumPrefixChange TraceMatchedSuffix
open scoped BigOperators
theorem solution (trace : Trace) : hybrid trace 0 = trace.source := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold trace; try unfold trace.source; first | rfl | simp_all | ring | omega | grind | aesop)
