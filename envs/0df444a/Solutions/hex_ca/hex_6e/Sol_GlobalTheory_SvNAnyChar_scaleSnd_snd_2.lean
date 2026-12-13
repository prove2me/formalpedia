-- Prove2me | solution 2 for GlobalTheory.SvNAnyChar.scaleSnd_snd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:51:07.697102+00:00
-- url     : https://prove2.me/submissions/a2f51f19-8ed1-4ad9-bc20-dc177700c51c

import Mathlib
import Definitions.hex_83.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneVonNeumannSchwartzBruhatTransverseLagrangiaStatement
import Definitions.hex_1e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterConductorExists
import Definitions.hex_0a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneVonNeumannSchwartzBruhatAnyCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.SvNAnyChar
theorem solution {k : Type} [Field k] {κ : Type} (c : k) (w : (κ → k) × (κ → k)) :
    (scaleSnd c w).2 = c • w.2 := by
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
  | (try unfold scaleSnd; first | rfl | simp_all | ring | omega | grind | aesop)
