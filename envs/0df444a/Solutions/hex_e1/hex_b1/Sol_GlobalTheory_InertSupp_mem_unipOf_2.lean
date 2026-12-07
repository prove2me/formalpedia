-- Prove2me | solution 2 for GlobalTheory.InertSupp.mem_unipOf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:36:07.578816+00:00
-- url     : https://prove2.me/submissions/95b75cfb-3ed8-433d-b088-4b6d78470d52

import Mathlib
import Definitions.hex_94.hex_91.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GodementJacquetZeta
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviEmbMulSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL ValuativeRel Matrix MeasureTheory
open GlobalTheory GlobalTheory.InertSupp
variable {n : Type} [Fintype n] [DecidableEq n]
variable (R : Type) [CommRing R]
variable {R}
open ValuativeRel Matrix MeasureTheory
variable {n : Type} [Fintype n] [DecidableEq n]
variable (R : Type) [CommRing R]
variable {R}
theorem solution {c : n → ℤ} {g : GL n R} :
    g ∈ _root_.GlobalTheory.InertSupp.unipOf R c ↔
      ∀ i j, ¬ c i < c j → (g : Matrix n n R) i j = (1 : Matrix n n R) i j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
