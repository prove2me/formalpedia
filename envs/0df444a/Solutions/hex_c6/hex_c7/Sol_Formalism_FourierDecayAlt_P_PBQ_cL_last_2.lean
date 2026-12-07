-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBQ.cL_last
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:17:01.23249+00:00
-- url     : https://prove2.me/submissions/ef72081d-e134-4bba-9a53-780451ebcf5c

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
