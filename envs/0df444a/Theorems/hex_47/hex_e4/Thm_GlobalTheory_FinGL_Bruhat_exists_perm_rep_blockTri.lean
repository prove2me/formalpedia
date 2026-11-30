-- Prove2me | Theorems.hex_47.hex_e4.Thm_GlobalTheory_FinGL_Bruhat_exists_perm_rep_blockTri
-- name    : GlobalTheory.FinGL.Bruhat.exists_perm_rep_blockTri
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:46:31.033691+00:00
-- url     : https://prove2.me/theorems/47e4cac3-85ae-4ea8-bdb0-e38085f278f1
-- title:
--   Bruhat: exists perm rep block Tri
-- statement:
--   The Bruhat construction uses the exists perm rep block Tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPermMatrixRepParabolicDoubleCoset.lean#L9-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPermMatrixRepParabolicDoubleCoset.lean#L9-L33

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_c9.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermMatrixRepParabolicDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.Parabolic GlobalTheory.IndefiniteRowSideFullHecke.BlockProductIsomorphism
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Bruhat

theorem GlobalTheory.FinGL.Bruhat.exists_perm_rep_blockTri : ∀ (F : Type) [Field F] (r : ℕ) (b b' : Fin r → ℕ), Monotone b → Monotone b' → ∀ g : GL (Fin r) F, ∃ (w : Equiv.Perm (Fin r)) (p' : blockTri (κ := F) b') (p : blockTri (κ := F) b), g = (p' : GL (Fin r) F) * permGL F w * (p : GL (Fin r) F) := by sorry
