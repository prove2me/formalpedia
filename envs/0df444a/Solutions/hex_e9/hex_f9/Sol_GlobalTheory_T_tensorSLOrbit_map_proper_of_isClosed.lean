-- Prove2me | solution 1 for GlobalTheory.T.tensorSLOrbit_map_proper_of_isClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T18:45:21.878802+00:00
-- url     : https://prove2.me/submissions/89d796d0-e5af-44fb-9ded-f11345296765

import Mathlib
import Definitions.hex_d5.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TensorSLOrbitMapProperOfIsClosed
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_cd.hex_29.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TensorSLOrbitMapProperOfIsClosedStatement
import Theorems.hex_bf.hex_36.Thm_GlobalTheory_ClassFin_orbit_proper_of_isClosed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) (d : Fin m → ℕ) (v : TIdx ι d → ℂ), IsClosed (orb d v) → ∀ C : ℝ, ∃ C' : ℝ, ∀ y : Matrix ι ι ℂ, y.det = 1 → nsq (act d v y) ≤ C → ∃ h : Matrix ι ι ℂ, h.det = 1 ∧ act d v h = v ∧ ∀ i j, ‖(h * y) i j‖ ≤ C' := by
  first | exact @GlobalTheory.ClassFin.orbit_proper_of_isClosed | exact GlobalTheory.ClassFin.orbit_proper_of_isClosed | (intros; apply GlobalTheory.ClassFin.orbit_proper_of_isClosed <;> assumption)
end _root_.GlobalTheory.T
