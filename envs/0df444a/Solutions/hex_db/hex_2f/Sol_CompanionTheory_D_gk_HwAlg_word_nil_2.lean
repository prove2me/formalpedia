-- Prove2me | solution 2 for CompanionTheory.D.gk.HwAlg.word_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:09.176075+00:00
-- url     : https://prove2.me/submissions/31a1c129-677c-45cb-8e51-192e7e911724

import Mathlib
import Definitions.hex_b8.hex_6f.Def_Formalism_HermitianCurvature_CapelliDeterminantAndBranching
import Definitions.hex_c5.hex_e6.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_EqSmulOfWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.FourierDecayAlt.Qr
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HwAlg
variable {U : Type} [AddCommGroup U] [Module ℂ U] {n : ℕ}
theorem solution (F : Fin n → Fin n → Module.End ℂ U) : word F [] = 1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold word; first | rfl | simp_all | ring | omega | grind | aesop)
