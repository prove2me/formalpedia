-- Prove2me | solution 2 for GlobalTheory.SplitScalar.realIdem_mul_of_real
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T02:55:03.776026+00:00
-- url     : https://prove2.me/submissions/83241078-baf7-4621-8584-b9244c68b36f

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmooth
import Definitions.hex_98.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChart
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitScalar
open GlobalTheory.LatVac GlobalTheory.DualPairCheck
variable {D : D7}
theorem parts_inj_aux {F E A B : Type} [Field F] [AddCommGroup E] [Module F E] [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B] (z : (A × B) ⊗[F] E)
    (h1 : TensorProduct.map (LinearMap.fst F A B) (LinearMap.id : E →ₗ[F] E) z = 0)
    (h2 : TensorProduct.map (LinearMap.snd F A B) (LinearMap.id : E →ₗ[F] E) z = 0) : z = 0 := by
  have key : ∀ w : (A × B) ⊗[F] E, TensorProduct.prodLeft F F A B E w =
      (TensorProduct.map (LinearMap.fst F A B) LinearMap.id w,
        TensorProduct.map (LinearMap.snd F A B) LinearMap.id w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]; rfl
    | tmul r e => rfl
    | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]; rfl
  apply (TensorProduct.prodLeft F F A B E).injective
  rw [key, h1, h2, map_zero]; rfl
theorem solution {a : AE D} (h : finPart D a = 0) : realIdem D * a = a := by
  have hi : infPart D (realIdem D) = 1 := by
    show (fstA D.host.F (pairA D.host.F 1 0)) ⊗ₜ[D.host.F] (1 : D.host.E) = 1
    rfl
  have hf : finPart D (realIdem D) = 0 := by
    show (sndA D.host.F (pairA D.host.F 1 0)) ⊗ₜ[D.host.F] (1 : D.host.E) = 0
    exact TensorProduct.zero_tmul _ _
  exact sub_eq_zero.1 (parts_inj_aux (A := Ainf D.host.F) (B := Af D.host.F) _
    (show infPart D (realIdem D * a - a) = 0 by rw [map_sub, map_mul, hi, one_mul, sub_self])
    (show finPart D (realIdem D * a - a) = 0 by rw [map_sub, map_mul, hf, h, zero_mul, sub_self]))

