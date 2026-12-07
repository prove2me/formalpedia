-- Prove2me | solution 1 for GlobalTheory.LeviNormal.levi_normalises_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:54:40.381968+00:00
-- url     : https://prove2.me/submissions/a16b01d1-dfbc-4054-a4c2-969c0f46c265

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
import Definitions.hex_03.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviNormalisesUnip
import Theorems.hex_31.hex_8d.Thm_P2M_GlobalTheory_LeviNormal_mat_mul__2d9738bcfc93
import Theorems.hex_b5.hex_24.Thm_P2M_GlobalTheory_LeviNormal_mat_one__f89620031ce3
import Theorems.hex_bb.hex_68.Thm_GlobalTheory_LeviNormal_conj_mem_gen
import Theorems.hex_9a.hex_95.Thm_GlobalTheory_LeviNormal_conj_mem_closure
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul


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
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.LeviNormal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.LeviNormal
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (n n₁ : ℕ) (Y : Spc F E n) (Y₁ : Spc F E n₁) (H : Plane E n n₁) (t : (AE F E)ˣ) (m : UA σ Y.J),
    IsLevi (W₁ := Y₁) H t 1 m → ∀ u ∈ unip σ Y H, m * u * m⁻¹ ∈ unip σ Y H ∧ m⁻¹ * u * m ∈ unip σ Y H := by
  intro F E _ _ _ _ _ σ n n₁ Y Y₁ H t m hL u hu
  obtain ⟨h1, -, h3⟩ := hL
  rw [mat_one', Matrix.mul_one] at h3
  have hmi : mat m⁻¹ * mat m = 1 := by rw [← mat_mul', inv_mul_cancel, mat_one']
  have hι' : mat m⁻¹ * incM F H.ι = incM F H.ι := by
    conv_lhs => rw [← h3]
    rw [← Matrix.mul_assoc, hmi, Matrix.one_mul]
  have hx' : mat m⁻¹ *ᵥ incV F H.x = (t⁻¹).1 • incV F H.x := by
    have e : incV F H.x = t.1 • (mat m⁻¹ *ᵥ incV F H.x) := by
      rw [← Matrix.mulVec_smul, ← h1, Matrix.mulVec_mulVec, hmi, Matrix.one_mulVec]
    conv_rhs => rw [e, smul_smul, Units.inv_mul, one_smul]
  constructor
  · refine conj_mem_closure _ m (fun v hv => conj_mem_gen H m t.1 (t⁻¹).1 (Units.mul_inv t) h1 hx' hι' v hv) u hu
  · have key := conj_mem_closure _ m⁻¹ (fun v hv => by
      have := conj_mem_gen H m⁻¹ (t⁻¹).1 t.1 (Units.inv_mul t) hx' (by rw [inv_inv]; exact h1) (by rw [inv_inv]; exact h3) v hv
      exact this) u hu
    rw [inv_inv] at key
    exact key
end GlobalTheory.LeviNormal
