-- Prove2me | solution 1 for GlobalTheory.DegreeRaise.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:36:18.249883+00:00
-- url     : https://prove2.me/submissions/3e11572c-c5ca-4ae7-a64e-b6d288f0ccc9

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_12.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegreeStatement
import Definitions.hex_8a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsotypicMonodromyPolynomialsRaiseDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.DegreeRaise
open GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a]
  [TameDescentExponentData K l e a] {ι : Type} [Fintype ι] [DecidableEq ι] {η H : ℕ}
namespace GlobalTheory.DegreeRaise
theorem _root_.solution {P : PhiMod O K l e a ι} {W : Submodule K (Vec K a ι)} (hM : ModHigh P W) (i : ℕ)
    (hi : i < l * e) (x : Vec K a ι) (hx : x ∈ part W (uL P i) ⊔ part W (MMHigh P)) :
    P.conn x - i • x ∈ part W (uL P (i + 1)) ⊔ part W (MMHigh P) := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  have h1 := hM.conn_graded i hi y hy
  have h2 : P.conn z - i • z ∈ part W (MMHigh P) :=
    sub_mem (hM.conn_high z hz) (Submodule.smul_of_tower_mem _ i hz)
  have : P.conn (y + z) - i • (y + z) = (P.conn y - i • y) + (P.conn z - i • z) := by
    rw [map_add, smul_add]
    abel
  rw [this]
  exact add_mem h1 (Submodule.mem_sup_right h2)
end GlobalTheory.DegreeRaise
