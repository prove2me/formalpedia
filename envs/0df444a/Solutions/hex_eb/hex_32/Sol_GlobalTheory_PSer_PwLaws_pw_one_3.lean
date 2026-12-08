-- Prove2me | solution 3 for GlobalTheory.PSer.PwLaws.pw_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:20:08.431425+00:00
-- url     : https://prove2.me/submissions/54963002-f1d6-4af6-80f3-c4b17bf094bb

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_10.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltFrobeniusIntegerPowerLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PSer GlobalTheory.PSer.PwLaws
variable {l : ℕ} [Fact l.Prime]
theorem solution (x : Fl l) : pw 1 x = x ^ l := by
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
