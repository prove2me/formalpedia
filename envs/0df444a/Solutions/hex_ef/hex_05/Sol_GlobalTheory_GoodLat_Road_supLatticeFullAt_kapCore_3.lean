-- Prove2me | solution 3 for GlobalTheory.GoodLat.Road.supLatticeFullAt_kapCore
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:58:01.893973+00:00
-- url     : https://prove2.me/submissions/65a6cbd0-9c55-4eba-81d9-8c36d5952323

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_8e.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SupremumLattice
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LMLatOfLIntegral
import Definitions.hex_dd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MLatAnyLevelOfFullLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLat GlobalTheory.GoodLat.Road
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.SupremumLattice
set_option maxHeartbeats 1000000
theorem solution {D : D7} (T : Core D) (j : ℕ) (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) :
    SupLatticeFullAt (kapCore T) j a n ↔ SupLatticeFullAt T j a n := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold SupLatticeFullAt; try unfold kapCore; first | tauto | simp_all | grind | aesop)
