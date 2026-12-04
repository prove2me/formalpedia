-- Prove2me | solution 1 for GlobalTheory.BCT.ClsFin.exists_aeval_of_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:10:31.550528+00:00
-- url     : https://prove2.me/submissions/4723b46f-7cfb-4c97-869f-5a388400ca02

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAevalEqOfSeparable
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_85.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitsModSqFiniteOfFields
import Definitions.hex_ce.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteSqEqOneOfFiniteAlgebra
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_0c.hex_c8.Def_GroundTheory_LocalFields_FiniteExtension
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_25.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTwistedClassesCharpoly
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_02.hex_d2.Thm_Formalism_IrreducibleCountingLemmas_Z_base_change_cyclic_vector
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.ClsFin
variable {G : Type} [Group G]
variable {K : Type} [Field K] {n : ℕ}
namespace GlobalTheory.BCT.ClsFin
theorem _root_.solution (a b : Matrix (Fin n) (Fin n) K) (hs : a.charpoly.Separable) (h : a * b = b * a) :
    ∃ p : K[X], b = aeval a p := by
  obtain ⟨e, he⟩ := Formalism.IrreducibleCountingLemmas.Z.base_change_cyclic_vector K (Fin n → K) (toLin' a) (by rw [charpoly_toLin']; exact hs)
  have key : ∀ (p : K[X]) (v : Fin n → K), aeval (toLin' a) p v = aeval a p *ᵥ v := by
    intro p v
    have h1 := aeval_algHom_apply (toLinAlgEquiv' (R := K) (n := Fin n)).toAlgHom a p
    exact LinearMap.congr_fun h1 v
  have hc : ∀ q : K[X], b * aeval a q = aeval a q * b := fun q => by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, mul_add, add_mul, hp, hq]
    | monomial k c =>
      rw [aeval_monomial]
      exact (Commute.mul_right (Algebra.commutes c b).symm (Commute.pow_right h.symm k)).eq
  obtain ⟨p, hp⟩ := he (b *ᵥ e)
  refine ⟨p, toLin'.injective (LinearMap.ext fun v => ?_)⟩
  obtain ⟨q, rfl⟩ := he v
  rw [key] at hp
  rw [key, toLin'_apply, toLin'_apply, mulVec_mulVec, hc, ← mulVec_mulVec, ← hp, mulVec_mulVec, mulVec_mulVec,
    ← map_mul, ← map_mul, mul_comm]
end GlobalTheory.BCT.ClsFin
