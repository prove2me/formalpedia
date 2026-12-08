-- Prove2me | solution 3 for ChkDv.c2E
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:34:27.316266+00:00
-- url     : https://prove2.me/submissions/90ff3ed9-c18a-4158-9dc9-8ecb902e3606

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_c2.hex_f1.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_DvConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ChkDv
open Formalism.BasicNotions
theorem solution : PI.Dv.projection_lemma_base_level ↔ Formalism.MainNotions.PrimeDegreeVariant.projection_lemma_base_level := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold PI.Dv.projection_lemma_base_level; try unfold Formalism.MainNotions.PrimeDegreeVariant.projection_lemma_base_level; first | tauto | simp_all | grind | aesop)
