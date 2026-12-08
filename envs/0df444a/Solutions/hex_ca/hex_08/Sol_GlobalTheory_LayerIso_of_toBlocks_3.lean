-- Prove2me | solution 3 for GlobalTheory.LayerIso.of_toBlocks
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:02:25.286487+00:00
-- url     : https://prove2.me/submissions/6bbf666d-c40b-41fb-b1bc-02daae94a70b

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_6b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryLayerCoordsToBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
open GlobalTheory GlobalTheory.LayerIso
variable {n m d : ℕ} {W : ℕ → Submodule ℂ (Fin n → ℂ)} {r : ℕ → ℕ}
  {U : ∀ b, Matrix (Fin n) (Fin (r b)) ℂ} {B : Fin d → Matrix (Fin n) (Fin n) ℂ} {deg : Fin d → ℕ}
theorem solution (c : ℕ) (z : {i : Fin d // deg i = c} → ℂ) (b : Fin m) :
    Matrix.of (toBlocks m U B deg c z b) = (U b)ᴴ * (∑ i, z i • B i.1) * U (b + c + 1) := by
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
  | (try unfold Matrix.of; try unfold toBlocks; try unfold deg; first | rfl | omega | ring | norm_num | simp_all | grind)
