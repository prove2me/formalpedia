-- Prove2me | solution 1 for GlobalTheory.T.lattice_element_decomposition_along_plane
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:16:12.848263+00:00
-- url     : https://prove2.me/submissions/1cb79566-0d26-454c-ae53-9cbb996d8f97

import Mathlib
import Definitions.hex_aa.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeElementDecompositionAlongPlane
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_39.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeElementDecompositionAlongPlaneStatement
import Theorems.hex_2e.hex_02.Thm_GlobalTheory_LatPlaneSplit_incM_vecMulVec_smul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
namespace GlobalTheory.LatPlaneSplit
theorem mulVec_vecMulVec' {R : Type} [CommRing R] {m k l : ℕ} (A : Matrix (Fin m) (Fin l) R) (u : Fin l → R)
    (y : Fin k → R) : Matrix.vecMulVec (A *ᵥ u) y = A * Matrix.vecMulVec u y := by
  ext i j
  simp [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
end GlobalTheory.LatPlaneSplit
end
end
section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
namespace GlobalTheory.LatPlaneSplit
theorem smul_vecMulVec' {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {m k : ℕ} (c : AF F) (x : Fin m → AE F E) (w : Fin k → AE F E) :
    c • Matrix.vecMulVec x w = Matrix.vecMulVec x (c • w) := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_smul_comm]
end GlobalTheory.LatPlaneSplit
end
end
section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
namespace GlobalTheory.LatPlaneSplit
theorem vecMulVec_add' {R : Type} [CommRing R] {m k : ℕ} (x : Fin m → R) (w w' : Fin k → R) :
    Matrix.vecMulVec x (w + w') = Matrix.vecMulVec x w + Matrix.vecMulVec x w' := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_add]
end GlobalTheory.LatPlaneSplit
end
end
section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
namespace GlobalTheory.LatPlaneSplit
theorem vecMulVec_neg' {R : Type} [CommRing R] {m k : ℕ} (x : Fin m → R) (w : Fin k → R) :
    Matrix.vecMulVec x (-w) = -Matrix.vecMulVec x w := by
  ext i j; simp [Matrix.vecMulVec_apply]
end GlobalTheory.LatPlaneSplit
end
end
section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
namespace GlobalTheory.LatPlaneSplit
theorem vecMulVec_zero' {R : Type} [CommRing R] {m k : ℕ} (x : Fin m → R) :
    Matrix.vecMulVec x (0 : Fin k → R) = 0 := by
  ext i j; simp [Matrix.vecMulVec_apply]
end GlobalTheory.LatPlaneSplit
end
end
section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
namespace GlobalTheory.LatPlaneSplit
theorem latAtV_split : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d n₁ : ℕ) (X : Spc F E n) (W : Spc F E d) (X₁ : Spc F E n₁) (H : Plane E n n₁) (j₀ j₁ : ℕ),
    H.IsAdapted σ B X X₁ j₀ j₁ → ∀ (v : Pl F), ∀ γ ∈ latAtV X W v,
      ∃ (a b : Fin d → AE F E) (z : Matrix (Fin n₁) (Fin d) (AE F E)), z ∈ latAtV X₁ W v ∧
        Matrix.vecMulVec (incV F H.x) a ∈ latAtV X W v ∧ Matrix.vecMulVec (incV F H.y) b ∈ latAtV X W v ∧
        γ = Matrix.vecMulVec (incV F H.x) a + incM F H.ι * z + Matrix.vecMulVec (incV F H.y) b := by
  intro F E _ _ _ _ _ σ B n d n₁ X W X₁ H j₀ j₁ hH v γ hγ
  induction hγ using AddSubgroup.closure_induction with
  | mem γ hγ =>
    obtain ⟨c, hc1, hc2, x, hx, y, hy, rfl⟩ := hγ
    obtain ⟨s, t, u, hs, ht, hu, rfl⟩ := hH.split x hx
    refine ⟨c • incV F (s • y), c • incV F (t • y), c • incM F (Matrix.vecMulVec u y), ?_, ?_, ?_, ?_⟩
    · exact AddSubgroup.subset_closure ⟨c, hc1, hc2, u, hu, y, hy, rfl⟩
    · refine AddSubgroup.subset_closure ⟨c, hc1, hc2, s • H.x, hs, y, hy, ?_⟩
      rw [incM_vecMulVec_smul, smul_vecMulVec']
    · refine AddSubgroup.subset_closure ⟨c, hc1, hc2, t • H.y, ht, y, hy, ?_⟩
      rw [incM_vecMulVec_smul, smul_vecMulVec']
    · rw [Matrix.add_vecMulVec, Matrix.add_vecMulVec, mulVec_vecMulVec']
      have hm : incM F (H.ι * Matrix.vecMulVec u y) = incM F H.ι * incM F (Matrix.vecMulVec u y) := by
        simp only [incM]; exact Matrix.map_mul
      have hadd : ∀ {p q : ℕ} (A B : Matrix (Fin p) (Fin q) E), incM F (A + B) = incM F A + incM F B := by
        intro p q A B; simp only [incM]; exact Matrix.map_add _ (map_add _) A B
      rw [hadd, hadd, hm, incM_vecMulVec_smul, incM_vecMulVec_smul, smul_add, smul_add, smul_vecMulVec', smul_vecMulVec', Matrix.mul_smul]
  | zero =>
    refine ⟨0, 0, 0, zero_mem _, ?_, ?_, ?_⟩
    · rw [vecMulVec_zero']; exact zero_mem _
    · rw [vecMulVec_zero']; exact zero_mem _
    · rw [vecMulVec_zero', vecMulVec_zero', Matrix.mul_zero]; simp
  | add γ γ' _ _ ih ih' =>
    obtain ⟨a, b, z, hz, ha, hb, rfl⟩ := ih
    obtain ⟨a', b', z', hz', ha', hb', rfl⟩ := ih'
    refine ⟨a + a', b + b', z + z', add_mem hz hz', ?_, ?_, ?_⟩
    · rw [vecMulVec_add']; exact add_mem ha ha'
    · rw [vecMulVec_add']; exact add_mem hb hb'
    · rw [vecMulVec_add', vecMulVec_add', Matrix.mul_add]; abel
  | neg γ _ ih =>
    obtain ⟨a, b, z, hz, ha, hb, rfl⟩ := ih
    refine ⟨-a, -b, -z, neg_mem hz, ?_, ?_, ?_⟩
    · rw [vecMulVec_neg']; exact neg_mem ha
    · rw [vecMulVec_neg']; exact neg_mem hb
    · rw [vecMulVec_neg', vecMulVec_neg', Matrix.mul_neg]; abel
end GlobalTheory.LatPlaneSplit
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d n₁ : ℕ) (X : Spc F E n) (W : Spc F E d) (X₁ : Spc F E n₁) (H : Plane E n n₁) (j₀ j₁ : ℕ),
    H.IsAdapted σ B X X₁ j₀ j₁ → ∀ (v : Pl F), ∀ γ ∈ latAtV X W v,
      ∃ (a b : Fin d → AE F E) (z : Matrix (Fin n₁) (Fin d) (AE F E)), z ∈ latAtV X₁ W v ∧
        Matrix.vecMulVec (incV F H.x) a ∈ latAtV X W v ∧ Matrix.vecMulVec (incV F H.y) b ∈ latAtV X W v ∧
        γ = Matrix.vecMulVec (incV F H.x) a + incM F H.ι * z + Matrix.vecMulVec (incV F H.y) b := by
  first | exact @GlobalTheory.LatPlaneSplit.latAtV_split | exact GlobalTheory.LatPlaneSplit.latAtV_split | (intros; apply GlobalTheory.LatPlaneSplit.latAtV_split <;> assumption)
