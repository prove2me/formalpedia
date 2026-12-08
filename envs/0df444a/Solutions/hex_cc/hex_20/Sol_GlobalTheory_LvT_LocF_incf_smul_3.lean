-- Prove2me | solution 3 for GlobalTheory.LvT.LocF.incf_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:43:27.330731+00:00
-- url     : https://prove2.me/submissions/d9b0bfee-d426-4dd3-9f43-5c7d4c18ff6f

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open GlobalTheory.LvT.LocF
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}
theorem solution (a : Lc.O) (x : Fin n → Lc.K) : a • x = (a : Lc.K) • x := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Lc.K; first | rfl | omega | ring | norm_num | simp_all | grind)
