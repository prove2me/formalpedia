-- Prove2me | solution 3 for GlobalTheory.FibreInt.flatForm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:47:55.793912+00:00
-- url     : https://prove2.me/submissions/864fe64e-d2b6-4efb-9ffe-4a500a7d57ed

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapFlatDerivativeStatement
import Definitions.hex_34.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgePowerEqFactorialDetStatement
import Definitions.hex_cb.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumePeriodTorusEqDetImaginaryStatement
import Definitions.hex_18.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormFibreIntegralEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FibreInt
theorem solution {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (τ : E → Matrix (Fin g) (Fin g) ℂ) (P u w : Pt E g) :
    om0 τ P ![u, w] = riem (dflat τ P u) (dflat τ P w) := by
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
  | (try unfold om0; try unfold riem; try unfold dflat; first | rfl | simp_all | ring | omega | grind | aesop)
