-- Prove2me | solution 1 for GlobalTheory.ConeArchDecay.exists_one_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:47:23.743487+00:00
-- url     : https://prove2.me/submissions/8b9d70b1-2326-4059-9aea-2fb458400e69

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Definitions.hex_f3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosure
import Definitions.hex_ae.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationTriplePeriodCaseAFourth
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartNeZero
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
import Definitions.hex_5a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeAArchimedeanSecond
import Theorems.hex_d6.hex_a8.Thm_GlobalTheory_ConeArchDecay_norm_piInf_le
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeArchDecay
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ConeArchDecay
theorem _root_.solution (B : Base F E) : ∃ M : ℝ, 0 ≤ M ∧ ∀ l : AE F E,
    1 + ∑ w, ‖piInf (B.emb w) l‖ ≤ (1 + M) * (1 + ∑ i, ∑ v : InfinitePlace F, ‖(GlobalTheory.XTermMaj.crd F E l i).1 v‖) := by
  set M : ℝ := ∑ w : InfinitePlace F, ∑ i, ‖(B.emb w).1 (Module.finBasis F E i)‖ with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M, hM0, fun l => ?_⟩
  set R := ∑ i, ∑ v : InfinitePlace F, ‖(GlobalTheory.XTermMaj.crd F E l i).1 v‖ with hR
  have hR0 : 0 ≤ R := by positivity
  have h1 : ∑ w, ‖piInf (B.emb w) l‖ ≤ M * R := by
    calc ∑ w, ‖piInf (B.emb w) l‖
        ≤ ∑ w, ∑ i, ‖(GlobalTheory.XTermMaj.crd F E l i).1 w‖ * ‖(B.emb w).1 (Module.finBasis F E i)‖ :=
          Finset.sum_le_sum fun w _ => norm_piInf_le (B.emb w) l
      _ ≤ ∑ w, ∑ i, ‖(GlobalTheory.XTermMaj.crd F E l i).1 w‖ * M := by
          refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun i _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          calc ‖(B.emb w).1 (Module.finBasis F E i)‖ ≤ ∑ i', ‖(B.emb w).1 (Module.finBasis F E i')‖ :=
                Finset.single_le_sum (f := fun i' => ‖(B.emb w).1 (Module.finBasis F E i')‖) (fun _ _ => norm_nonneg _)
                  (Finset.mem_univ i)
            _ ≤ M := Finset.single_le_sum (f := fun w' : InfinitePlace F => ∑ i', ‖(B.emb w').1 (Module.finBasis F E i')‖)
                  (fun _ _ => by positivity) (Finset.mem_univ w)
      _ = M * R := by
          rw [hR, Finset.mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => mul_comm _ _
  nlinarith
end GlobalTheory.ConeArchDecay
