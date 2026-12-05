-- Prove2me | solution 1 for GlobalTheory.VacResNonvan.symp_vecMulVec_self_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:56:33.292922+00:00
-- url     : https://prove2.me/submissions/00a3c9e0-5a90-40eb-b8d0-8f8286bebc2f

import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_62.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCoordinateInjectionAdapted
import Theorems.hex_5d.hex_8d.Thm_GlobalTheory_VacResNonvan_hTens_vecMulVec_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
open GlobalTheory GlobalTheory.VacResNonvan
theorem solution (F E : Type) [Field F] [NumberField F] [Field E] [Algebra F E]
    (σ : E →ₐ[F] E) {n d : ℕ} (J : Matrix (Fin n) (Fin n) E) (JW : Matrix (Fin d) (Fin d) E) (ξ : AE F E)
    (x : Fin n → E) (hx : form σ J x x = 0) (a b : Fin d → AE F E) :
    symp (R := AF F) (cA σ) ξ (incM F J) (incM F JW) (Matrix.vecMulVec (incV F x) a)
      (Matrix.vecMulVec (incV F x) b) = 0 := by
  have hc : ∀ e : E, cA σ (inclR (F := F) (AF F) e) = inclR (F := F) (AF F) (σ e) := fun e => rfl
  have h0 : (∑ i, ∑ k, incV F x i * incM F J i k * cA σ (incV F x k)) = 0 := by
    have e : (∑ i, ∑ k, incV F x i * incM F J i k * cA σ (incV F x k)) =
        inclR (F := F) (AF F) (form σ J x x) := by
      simp only [form, dotProduct, Matrix.mulVec, incV, incM, Matrix.map_apply, hc, map_sum, map_mul,
        Finset.mul_sum, mul_assoc]
    rw [e, hx, map_zero]
  rw [GlobalTheory.WeilM.symp, hTens_vecMulVec_gen, h0, zero_mul, mul_zero, map_zero]
