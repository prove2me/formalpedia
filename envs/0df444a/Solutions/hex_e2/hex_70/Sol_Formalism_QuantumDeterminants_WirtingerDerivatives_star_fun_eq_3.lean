-- Prove2me | solution 3 for Formalism.QuantumDeterminants.WirtingerDerivatives.star_fun_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:38:37.453544+00:00
-- url     : https://prove2.me/submissions/5f5ecc1e-70ec-4367-abee-943832d3e12e

import Definitions.hex_6a.hex_69.Def_Formalism_FormalDegreeBessel_StatementWR
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
open Filter
noncomputable section
open Formalism Formalism.QuantumDeterminants
open Formalism.QuantumDeterminants.WirtingerDerivatives
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem solution (k : Fin m) :
    (fun y : Fin m → ℂ => star (y k)) = fun y => (Complex.conjCLE : ℂ →L[ℝ] ℂ) (y k) := by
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
