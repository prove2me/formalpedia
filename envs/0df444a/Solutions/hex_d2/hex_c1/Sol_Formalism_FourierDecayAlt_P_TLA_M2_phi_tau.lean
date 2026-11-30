-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.M2.phi_tau
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:52:29.981133+00:00
-- url     : https://prove2.me/submissions/dc991b00-013f-4e27-88a8-8711f75f1b3a

import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ}
theorem _root_.solution (L : LevelData A r) : L.ζ * L.ζbi * L.GGi * (L.TT • L.ζi) = L.TT • (L.ζbi * L.GGi)  := by
  have c1 : Commute L.ζ L.ζbi := L.fns_comm _ (by simp) _ (by simp)
  have c2 : Commute L.GGi L.ζi := L.fns_comm _ (by simp) _ (by simp)
  have c3 : Commute L.ζ L.GGi := L.fns_comm _ (by simp) _ (by simp)
  have c4 : Commute L.ζ L.ζi := L.fns_comm _ (by simp) _ (by simp)
  rw [mul_smul_comm]
  congr 1
  calc L.ζ * L.ζbi * L.GGi * L.ζi = L.ζbi * (L.ζ * L.GGi) * L.ζi := by rw [c1.eq]; simp only [mul_assoc]
    _ = L.ζbi * L.GGi * (L.ζ * L.ζi) := by rw [c3.eq]; simp only [mul_assoc]
    _ = L.ζbi * L.GGi := by rw [L.ζ_ζi, mul_one]

