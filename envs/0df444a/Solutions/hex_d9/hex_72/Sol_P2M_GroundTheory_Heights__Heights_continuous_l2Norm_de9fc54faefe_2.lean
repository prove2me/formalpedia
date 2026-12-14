-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_continuous_l2Norm_de9fc54faefe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:48.439329+00:00
-- url     : https://prove2.me/submissions/272f99ef-0362-4678-aada-1d663a28d4df

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_c8.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_Comparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial NumberField
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
theorem solution {m : ℕ} : Continuous (fun w : Fin m → ℂ ↦ l2Norm w) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold l2Norm; first | fun_prop | continuity | measurability | simp_all | aesop)
