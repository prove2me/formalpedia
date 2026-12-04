-- Prove2me | Theorems.hex_42.hex_f7.Thm_GlobalTheory_DualFinitelyGenerated_dual_fg
-- name    : GlobalTheory.DualFinitelyGenerated.dual_fg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:38:31.696737+00:00
-- url     : https://prove2.me/theorems/42f701a5-bc5f-5492-8f34-d651840ba2a3
-- title:
--   Dual Finitely Generated: dual fg
-- statement:
--   The Dual Finitely Generated construction uses the dual fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HformSingleApply.lean#L15-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HformSingleApply.lean#L15-L59

import Definitions.hex_e3.hex_17.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistChoiceExample
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_2d.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HformSingleApply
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

theorem GlobalTheory.DualFinitelyGenerated.dual_fg (H : Matrix (Fin d) (Fin d) K) (hH : H.det ≠ 0)
    (T : Submodule (𝓞 K) (Fin d → K)) (hT : Submodule.IsLattice K T) :
    (Formalism.HermitianLatticesTheory.dual (Formalism.DivisionValues.hform H) T).FG := by sorry
