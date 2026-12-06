-- Prove2me | solution 1 for GlobalTheory.SgnFun.mem_NI_sgn_true
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:37:11.972616+00:00
-- url     : https://prove2.me/submissions/068de547-8a5b-4017-9686-4a4aaddbb4e6

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_97.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompatStatement
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicCuspFormsHermitianSpaceSignTwist
import Theorems.hex_3a.hex_9a.Thm_GlobalTheory_SgnFun_mem_closure_equiv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Grid
variable {D : D7}
section Sign
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end Sign
end GlobalTheory.Grid
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.SgnFun
variable {D : D7}
variable {θ : InfFam D} {V : HSp D}
theorem solution {r : ℕ} (C : Matrix (Fin V.rank) (Fin r) D.host.E) (g : GA D (sgn true V)) :
    g ∈ NI (sgn true V) C ↔ ofSgn true V g ∈ NI V C := by
  unfold NI
  refine mem_closure_equiv (ofSgn true V) (fun x => ?_) g
  have e2 : Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) C * (sgn true V).gram =
      -(Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) C * V.gram) := by
    rw [neg_gram, Matrix.mul_neg]
  simp only [Set.mem_ofPred_eq]
  refine and_congr Iff.rfl (and_congr ?_ (forall_congr' fun y => imp_congr ?_ Iff.rfl))
  · rw [e2, Matrix.map_neg _ (fun a => map_neg _ a), Matrix.neg_mul, neg_eq_zero]
    rfl
  · rw [e2, Matrix.neg_mulVec, neg_eq_zero]
