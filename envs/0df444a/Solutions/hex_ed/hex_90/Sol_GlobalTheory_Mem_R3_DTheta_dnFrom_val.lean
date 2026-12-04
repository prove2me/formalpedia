-- Prove2me | solution 1 for GlobalTheory.Mem.R3.DTheta.dnFrom_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:28:00.790485+00:00
-- url     : https://prove2.me/submissions/50e90fd2-a6c0-4c1a-a179-e57e2853f39f

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_dc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodProjectorSmallestSpaceForms
import Theorems.hex_7d.hex_82.Thm_GlobalTheory_Mem_R3_DTheta_ioC_val
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DTheta
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.Mem.R3.DTheta
theorem _root_.solution (R : RealDat D A Ks) (F : Face D A) (tupT : D.what₂.Tup → T) (hm : 0 < D.R.m) (hTop : TopMultH R)
    (b : Bool) (μ : D.what₂.Tup) : ∀ n, n ≤ D.R.m - 1 → ∀ (y : (toChainReal R F tupT hm hTop).CC b μ n)
      (y' : R.CC (tupT μ) n), y.1 = y'.1 →
      (Lift.dnFrom ((toChainReal R F tupT hm hTop).CC b μ) ((toChainReal R F tupT hm hTop).ioC b μ) n y).1 =
        (Lift.dnFrom (R.CC (tupT μ)) (R.ioY (tupT μ)) n y').1 := by
  intro n
  induction n with
  | zero => intro _ y y' h; exact h
  | succ n ih =>
    intro hn y y' h
    have hy : y.1 ∈ R.CC (tupT μ) (n + 1) := by rw [h]; exact y'.2
    have e : (⟨y.1, hy⟩ : R.CC (tupT μ) (n + 1)) = y' := Subtype.ext h
    refine ih (by omega) _ _ ?_
    rw [ioC_val R F tupT hm hTop b μ n (by omega) y hy, e]
end GlobalTheory.Mem.R3.DTheta
