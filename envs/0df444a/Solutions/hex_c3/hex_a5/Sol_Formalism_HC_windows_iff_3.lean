-- Prove2me | solution 3 for Formalism.HC.windows_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:56:17.67848+00:00
-- url     : https://prove2.me/submissions/d9a23b14-10ef-44e9-91a7-ce91e8b82a37

import Definitions.hex_e9.hex_63.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopDefs
import Definitions.hex_d3.hex_f1.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_Window
import Definitions.hex_af.hex_30.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopWin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open Formalism Formalism.HC
theorem solution {eps : ℝ} (Fm : FamCore eps) (la : ℝ) : Fm.Windows la ↔ HasWindows Fm.Win la := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Fm.Windows; try unfold HasWindows; try unfold Fm.Win; first | tauto | simp_all | grind | aesop)
