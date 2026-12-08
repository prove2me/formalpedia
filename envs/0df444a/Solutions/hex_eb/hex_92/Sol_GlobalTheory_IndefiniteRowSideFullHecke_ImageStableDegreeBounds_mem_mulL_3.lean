-- Prove2me | solution 3 for GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds.mem_mulL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:16:30.319977+00:00
-- url     : https://prove2.me/submissions/2d196167-6929-4f11-b054-f419e22dd9b4

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds
open PowerSeries GlobalTheory.BK
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem solution {P : PhiMod O K l e a ι} {f : K⟦X⟧} {x : Vec K a ι} :
    x ∈ mulL P f ↔ ∃ y ∈ P.L, f • y = x := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold mulL; try unfold P.L; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
