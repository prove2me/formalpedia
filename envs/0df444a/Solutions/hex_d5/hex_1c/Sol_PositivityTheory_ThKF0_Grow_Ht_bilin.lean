-- Prove2me | solution 1 for PositivityTheory.ThKF0.Grow.Ht.bilin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:41:43.070414+00:00
-- url     : https://prove2.me/submissions/3dce3ec9-8e24-44ea-afed-9540d16ccc5d

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_49.hex_28.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowHt
import Theorems.hex_81.hex_7b.Thm_PositivityTheory_ThKF0_Grow_Ht_expand
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow PositivityTheory.ThKF0.Grow.Ht
open scoped Matrix NNReal ENNReal Classical TensorProduct
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F]
variable {κ : Type} [Fintype κ]
variable {E : Type} [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.ThKF0.Grow.Ht
theorem _root_.solution {R A ι : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype ι] (β : Module.Basis ι R A) {n d : ℕ}
    (l : Matrix (Fin n) (Fin d) A →ₗ[R] R) (u : Matrix (Fin n) (Fin d) A) (M : Matrix (Fin n) (Fin n) A)
    (N : Matrix (Fin d) (Fin d) A) : l (M * u * Nᵀ) = ∑ p : (Fin n × Fin n × ι) × (Fin d × Fin d × ι),
      β.repr (M p.1.1 p.1.2.1) p.1.2.2 * β.repr (N p.2.1 p.2.2.1) p.2.2.2 *
        l (Matrix.single p.1.1 p.1.2.1 (β p.1.2.2) * u * (Matrix.single p.2.1 p.2.2.1 (β p.2.2.2))ᵀ) := by
  refine (congrArg₂ (fun A B => l (A * u * Bᵀ)) (expand β M) (expand β N)).trans ?_
  rw [Fintype.sum_prod_type (α₁ := Fin n × Fin n × ι) (α₂ := Fin d × Fin d × ι), Matrix.sum_mul, Matrix.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.transpose_sum, Matrix.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring
end PositivityTheory.ThKF0.Grow.Ht
