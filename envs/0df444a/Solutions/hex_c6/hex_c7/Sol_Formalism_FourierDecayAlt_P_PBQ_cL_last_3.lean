-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.PBQ.cL_last
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:27:38.928482+00:00
-- url     : https://prove2.me/submissions/405d6eb6-9b8c-425d-9162-b6017c349d03

import Definitions.hex_bf.hex_3d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDomP
import Definitions.hex_c2.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UwClosedSubgroup
import Definitions.hex_8b.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RulesOnPbT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBQ
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k : ℕ}
theorem solution {j ρ : ℕ} (a : Fin j → ℂ) (v : Fin (2 * ρ + k + 1)) (α : Fin j) :
    (cL (k := k) (ρ := ρ) a) v α = if v.val = 2 * ρ + k then a (Fin.rev α) else 0 := by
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
  | (try unfold v.val; try unfold Fin.rev; first | rfl | omega | ring | norm_num | simp_all | grind)
