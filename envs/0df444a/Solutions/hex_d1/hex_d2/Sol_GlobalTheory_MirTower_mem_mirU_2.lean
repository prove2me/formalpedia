-- Prove2me | solution 2 for GlobalTheory.MirTower.mem_mirU
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:49:00.234001+00:00
-- url     : https://prove2.me/submissions/14ab36bc-b951-4f08-8e10-4cf5b4f8c45b

import Mathlib
import Definitions.hex_14.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerLawUpperTriangularUnipotentAdelic
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.MirTower
variable {R : Type} [CommRing R] {a : ℕ}
theorem solution {m : ℕ} {g : GL (Fin a) R} :
    g ∈ mirU R a m ↔ ∀ i k : Fin a, m ≤ (i : ℕ) → k ≤ i → g.val i k = (1 : Matrix (Fin a) (Fin a) R) i k := by 
  exact Iff.rfl
