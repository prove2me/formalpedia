-- Prove2me | solution 1 for GlobalTheory.RowsOrb.Basic.exists_smul_mem_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:20:11.471185+00:00
-- url     : https://prove2.me/submissions/d89ed68e-b670-4829-9034-55ed77b7cb67

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsBisBis
import Definitions.hex_3e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitLatticeUnimodularAndPrimitive
import Theorems.hex_15.hex_28.Thm_GlobalTheory_NonzeroSmulMemSpanLattice_exists_ne_zero_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowsOrb GlobalTheory.RowsOrb.Basic
variable {E V : Type*} [Field E] [NumberField E] [AddCommGroup V] [Module E V] [Module (𝓞 E) V]
  [IsScalarTower (𝓞 E) E V]
namespace GlobalTheory.RowsOrb.Basic
theorem _root_.solution (Λ : Submodule (𝓞 E) V) (hL : Submodule.IsLattice E Λ) (v : V) :
    ∃ o : 𝓞 E, o ≠ 0 ∧ o • v ∈ Λ := by
  first
  | exact @_root_.GlobalTheory.NonzeroSmulMemSpanLattice.exists_ne_zero_smul_mem
  | exact _root_.GlobalTheory.NonzeroSmulMemSpanLattice.exists_ne_zero_smul_mem
  | (apply _root_.GlobalTheory.NonzeroSmulMemSpanLattice.exists_ne_zero_smul_mem <;> assumption)
  | (intros; apply _root_.GlobalTheory.NonzeroSmulMemSpanLattice.exists_ne_zero_smul_mem <;> assumption)
  | (intros; apply @_root_.GlobalTheory.NonzeroSmulMemSpanLattice.exists_ne_zero_smul_mem <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.NonzeroSmulMemSpanLattice.exists_ne_zero_smul_mem ..)
end GlobalTheory.RowsOrb.Basic
