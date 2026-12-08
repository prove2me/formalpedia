-- Prove2me | solution 3 for GlobalTheory.MirTower.mem_mirU
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:06:52.165552+00:00
-- url     : https://prove2.me/submissions/fb4f0d4a-9e2f-43fe-bf3d-d7734ed71de9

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
