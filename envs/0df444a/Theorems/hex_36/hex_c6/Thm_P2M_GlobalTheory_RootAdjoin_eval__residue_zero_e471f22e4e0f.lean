-- Prove2me | Theorems.hex_36.hex_c6.Thm_P2M_GlobalTheory_RootAdjoin_eval__residue_zero_e471f22e4e0f
-- name    : P2M_GlobalTheory_RootAdjoin_eval__residue_zero_e471f22e4e0f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:55:40.98005+00:00
-- url     : https://prove2.me/theorems/36c66a1c-8ee2-4110-a583-eb7c67659a94
-- title:
--   P2 M Global Theory Root Adjoin eval  residue zero e471f22e4e0f: P2 M Global Theory Root Adjoin eval  residue zero e471f22e4e0f
-- statement:
--   The P2 M Global Theory Root Adjoin eval  residue zero e471f22e4e0f construction uses the P2 M Global Theory Root Adjoin eval  residue zero e471f22e4e0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularAdjoinRoots.lean#L101-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularAdjoinRoots.lean#L101-L106

import Mathlib
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularAdjoinRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open MvPolynomial
open GlobalTheory GlobalTheory.RootAdjoin
variable {R : Type} [CommRing R] {r : ℕ} (n : ℕ) (x : Fin r → R)

theorem P2M_GlobalTheory_RootAdjoin_eval__residue_zero_e471f22e4e0f {R : Type} [CommRing R] [IsLocalRing R] {r : ℕ}
    (f : MvPolynomial (Fin r) R) : eval₂ (residue R) 0 f = residue R (constantCoeff f) := by sorry

alias «GlobalTheory».«RootAdjoin».«eval₂_residue_zero» := P2M_GlobalTheory_RootAdjoin_eval__residue_zero_e471f22e4e0f
