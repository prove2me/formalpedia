-- Prove2me | solution 1 for GlobalTheory.NablaDensity.simple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:45:54.325234+00:00
-- url     : https://prove2.me/submissions/5d7f055b-ff80-4661-bcb7-5ff8a88d167f

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_13.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightTensorDualRepDualHighestWeightAtEmbedding
import Definitions.hex_28.hex_e5.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_FiniteDimensionalNablaSq
import Definitions.hex_2c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualWeylHighestWeightSpaceLineField
import Definitions.hex_8f.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NablaSqEndomorphismEqSumGLOperators
import Theorems.hex_8e.hex_4c.Thm_GlobalTheory_NablaDensity_rho_mem
import Theorems.hex_10.hex_8b.Thm_GlobalTheory_NablaDensity_nontrivial
import Theorems.hex_99.hex_17.Thm_Formalism_L2_Theta_ThetaTied_nontrivial
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NablaDensity
variable (k : Type) [Field k] (N : ℕ) (lam : DomWeight N)
namespace GlobalTheory.NablaDensity
theorem _root_.solution (hS : ∀ M : Submodule k (MvPolynomial (Fin N × Fin N) k), M ≤ nablaSq k N lam →
      (∀ g : GL (Fin N) k, ∀ f ∈ M, sqAct k N lam g f ∈ M) → M = ⊥ ∨ M = nablaSq k N lam) :
    IsSimpleModule (spanAlg k N lam) (nablaSq k N lam) := by
  haveI := nontrivial k N lam
  refine { eq_bot_or_eq_top := fun S => ?_ }
  let M : Submodule k (MvPolynomial (Fin N × Fin N) k) :=
    (S.restrictScalars k).map (nablaSq k N lam).subtype
  have hMle : M ≤ nablaSq k N lam := by
    rintro _ ⟨v, _, rfl⟩
    exact v.2
  have hst : ∀ g : GL (Fin N) k, ∀ f ∈ M, sqAct k N lam g f ∈ M := by
    rintro g _ ⟨v, hv, rfl⟩
    refine ⟨rho k N lam g v, ?_, rfl⟩
    have := S.smul_mem (⟨rho k N lam g, rho_mem k N lam g⟩ : spanAlg k N lam) hv
    exact this
  rcases hS M hMle hst with h | h
  · left
    rw [eq_bot_iff]
    intro v hv
    have h2 : (v : MvPolynomial (Fin N × Fin N) k) ∈ M := ⟨v, hv, rfl⟩
    rw [h, Submodule.mem_bot] at h2
    rw [Submodule.mem_bot]
    exact Subtype.ext h2
  · right
    rw [eq_top_iff]
    intro v _
    have h2 : (v : MvPolynomial (Fin N × Fin N) k) ∈ M := by rw [h]; exact v.2
    obtain ⟨w, hw, hwv⟩ := h2
    have : w = v := Subtype.ext hwv
    exact this ▸ hw
end GlobalTheory.NablaDensity
