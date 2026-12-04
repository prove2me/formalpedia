-- Prove2me | solution 1 for GlobalTheory.PMon.Fil_act
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T18:15:08.83428+00:00
-- url     : https://prove2.me/submissions/f564ac50-032d-4d14-941a-a92d522ca031

import Mathlib
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmSt
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst TensorProduct
open GlobalTheory GlobalTheory.PMon
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {P}
theorem solution (g : GQ l) {a : ℤ} {x : P.R.BdR} (hx : x ∈ Fil P a) : P.actQdR g x ∈ Fil P a := by
  have hg : g ∈ GK (botExt l) := by simp [GK, botExt]
  have := (P.PD (botExt l)).Fil_G ⟨g, hg⟩ a x hx
  rw [P.PD_actdR] at this
  exact this
