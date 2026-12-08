-- Prove2me | solution 3 for Formalism.QuantumDeterminants.WirtingerDerivatives.wirtBar_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:59:48.809763+00:00
-- url     : https://prove2.me/submissions/eefe10df-260b-4763-becf-e0e8b64475d3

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
theorem solution (l : Fin m) (g : (Fin m → ℂ) → E) (x : Fin m → ℂ) :
    wirtBar l g x = Wc (Pi.single l 1) (Pi.single l Complex.I) Complex.I (fderiv ℝ g x) := by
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
  | (try unfold wirtBar; try unfold Pi.single; try unfold Complex.I; first | rfl | omega | ring | norm_num | simp_all | grind)
