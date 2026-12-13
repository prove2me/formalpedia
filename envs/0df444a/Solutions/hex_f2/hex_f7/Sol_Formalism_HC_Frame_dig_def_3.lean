-- Prove2me | solution 3 for Formalism.HC.Frame.dig_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:50:45.762286+00:00
-- url     : https://prove2.me/submissions/f7347a26-4ff3-42c9-b49a-f23298351a08

import Mathlib
import Definitions.hex_7d.hex_df.Def_Formalism_FrobeniusOrbits_Statement
import Definitions.hex_b6.hex_d7.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ZsmulGeneratorEqZeroOfProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.HC
open Formalism.FrobeniusOrbits
open Formalism.HC.Frame
variable (φ : Frame)
theorem solution (s : ℕ) : φ.dig s = s • φ.a0 := by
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
  | (try unfold dig; first | rfl | simp_all | ring | omega | grind | aesop)
