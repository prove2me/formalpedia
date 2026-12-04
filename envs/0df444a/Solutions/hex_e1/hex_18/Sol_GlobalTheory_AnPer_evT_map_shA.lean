-- Prove2me | solution 1 for GlobalTheory.AnPer.evT_map_shA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:19:20.177286+00:00
-- url     : https://prove2.me/submissions/c331bb2c-f53f-4728-ab53-a5947b53c070

import Mathlib
import Definitions.hex_3a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTaylorExpansionOrderOne
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_8f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyShiftMem
import Definitions.hex_33.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorPolynomialEvalAlgebraFormalProperties
import Definitions.hex_85.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorShear
import Definitions.hex_55.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorHolomorphicExtOfValues
import Definitions.hex_57.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorSubValueEqSumSqZeroVectorStatement
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CloseTaylorShift
import Theorems.hex_c0.hex_7d.Thm_GlobalTheory_AnPer_Charts_shA_apply
import Theorems.hex_13.hex_96.Thm_GlobalTheory_AnPer_Hol_ev_apply
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology TopologicalSpace TensorProduct
open GlobalTheory.AnPer GlobalTheory.PeriodFamily
open GlobalTheory GlobalTheory.AnPer
namespace GlobalTheory.AnPer
theorem _root_.solution {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ} {K : Charts F}
    {R : Type} [CommRing R] [Algebra ℂ R] {l : Λ} {k k' : K.K} (h : K.le l k' k) (p : Tot I g) (hp : p ∈ K.W k')
    (y : R ⊗[ℂ] Hol (K.W k)) :
    evT R p hp (Algebra.TensorProduct.map (AlgHom.id ℂ R) (Charts.shA h) y) =
      evT R (F.shift l p) (K.maps h p hp) y := by
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul x y =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul,
      AlgHom.comp_apply, AlgHom.comp_apply, Hol.ev_apply, Hol.ev_apply, Charts.shA_apply, Charts.fn_sh h y hp]
    rfl
end GlobalTheory.AnPer
