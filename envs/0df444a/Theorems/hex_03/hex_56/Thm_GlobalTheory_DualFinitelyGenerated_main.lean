-- Prove2me | Theorems.hex_03.hex_56.Thm_GlobalTheory_DualFinitelyGenerated_main
-- name    : GlobalTheory.DualFinitelyGenerated.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:28:21.33274+00:00
-- url     : https://prove2.me/theorems/03564af2-13df-522f-a791-65a2a5a54edf
-- title:
--   Dual Finitely Generated: main
-- statement:
--   The Dual Finitely Generated construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HformSingleApply.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HformSingleApply.lean#L61-L65

import Definitions.hex_e3.hex_17.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistChoiceExample
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_2d.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HformSingleApply
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.DualFinitelyGenerated
variable {K : Type} [Field K] [NumberField K] [StarRing K] {d : ℕ}

theorem GlobalTheory.DualFinitelyGenerated.main : ∀ {K : Type} [inst : Field K] [NumberField K] [inst_2 : StarRing K] {d : ℕ}
    (H : Matrix (Fin d) (Fin d) K), Matrix.det H ≠ (0 : K) →
    ∀ (T : Submodule (NumberField.RingOfIntegers K) (Fin d → K)), Submodule.IsLattice K T →
      Submodule.FG (Formalism.HermitianLatticesTheory.dual (Formalism.DivisionValues.hform H) T) := by sorry
