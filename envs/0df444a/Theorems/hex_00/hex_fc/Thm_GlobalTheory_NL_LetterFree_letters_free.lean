-- Prove2me | Theorems.hex_00.hex_fc.Thm_GlobalTheory_NL_LetterFree_letters_free
-- name    : GlobalTheory.NL.LetterFree.letters_free
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:45:30.110125+00:00
-- url     : https://prove2.me/theorems/00fc1a2c-4f75-5711-a73d-eb1ff99db2ad
-- title:
--   Letter Free: letters free
-- statement:
--   The Letter Free construction uses the letters free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LettersFree.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LettersFree.lean#L10-L15

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_74.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLetterBasis
import Definitions.hex_81.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LettersFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.LetterFree

theorem GlobalTheory.NL.LetterFree.letters_free : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), WachLatticeFreeGlobal D HW F := by sorry
