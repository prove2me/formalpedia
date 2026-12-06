-- Prove2me | solution 1 for GlobalTheory.T.nablaSq_endomorphism_eq_sum_GL_operators
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:11:34.070378+00:00
-- url     : https://prove2.me/submissions/7005432d-e3e5-44e2-baaf-53bf955544c8

import Mathlib
import Definitions.hex_8f.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NablaSqEndomorphismEqSumGLOperators
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_05.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NablaSqEndomorphismEqSumGLOperatorsStatement
import Theorems.hex_3a.hex_9e.Thm_GlobalTheory_Alc_hw_line_field
import Theorems.hex_bb.hex_d5.Thm_GlobalTheory_AlgWtF_DDHw_sqAct_diag
import Theorems.hex_9d.hex_5c.Thm_GlobalTheory_NablaDensity_coeff_sqAct_diag
import Theorems.hex_68.hex_f9.Thm_GlobalTheory_NablaDensity_extremal_mem
import Theorems.hex_4c.hex_d0.Thm_GlobalTheory_NablaDensity_extremal_ne
import Theorems.hex_10.hex_8b.Thm_GlobalTheory_NablaDensity_nontrivial
import Theorems.hex_8e.hex_4c.Thm_GlobalTheory_NablaDensity_rho_mem
import Theorems.hex_d8.hex_31.Thm_GlobalTheory_NablaDensity_spanAlg_smul
import Theorems.hex_03.hex_d7.Thm_GlobalTheory_NablaDensity_spanAlg_toSubmodule
import Theorems.hex_0e.hex_8d.Thm_GlobalTheory_NablaDensity_weight_rowW_apply
import Theorems.hex_a8.hex_cd.Thm_GlobalTheory_WeylDimGL_finiteDimensional_nablaSq
import Theorems.hex_73.hex_ff.Thm_PI_WGB_natW_add_A
import Theorems.hex_a8.hex_07.Thm_PI_WGB_natW_anti_A
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.NablaDensity
variable (k : Type) [Field k] (N : ℕ) (lam : DomWeight N)
theorem simple (hS : ∀ M : Submodule k (MvPolynomial (Fin N × Fin N) k), M ≤ nablaSq k N lam →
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
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.NablaDensity
theorem weightLine : ∀ (k : Type) [Field k] [CharZero k] (N : ℕ) (lam : DomWeight N)
    (f : MvPolynomial (Fin N × Fin N) k), f ∈ nablaSq k N lam →
    (∀ t : Fin N → kˣ, sqAct k N lam (diagGL k N t) f = ((∏ a, t a ^ lam.w a : kˣ) : k) • f) →
    ∃ c : k, f = c • extremal k N lam := by
  intro k _ _ N lam f hf hwt
  classical
  have hhom : MvPolynomial.IsWeightedHomogeneous (Formalism.GradedWeylDivisibility.rowW N N) f lam.natW := by
    intro m hm
    funext a
    rw [weight_rowW_apply]
    let u2 : kˣ := Units.mk0 2 two_ne_zero
    let t : Fin N → kˣ := Pi.mulSingle a u2
    have hpn : ∀ n : Fin N → ℕ, ∏ b, ((t b : kˣ) : k) ^ n b = 2 ^ n a := by
      intro n
      rw [Finset.prod_eq_single a]
      · simp [t, u2]
      · intro b _ hb
        simp [t, Pi.mulSingle_eq_of_ne hb]
      · simp
    have hp1 : ∏ b, ((t b : kˣ) : k) = 2 := by
      have := hpn (fun _ => 1)
      simpa using this
    have hpz : ((∏ b, t b ^ lam.w b : kˣ) : k) = 2 ^ lam.w a := by
      rw [Units.coe_prod]
      rw [Finset.prod_eq_single a]
      · simp [t, u2, Units.val_zpow_eq_zpow_val]
      · intro b _ hb
        simp [t, Pi.mulSingle_eq_of_ne hb]
      · simp
    have h1 := congrArg (MvPolynomial.coeff m) (hwt t)
    rw [coeff_sqAct_diag, MvPolynomial.coeff_smul, smul_eq_mul, hp1, hpn, hpz] at h1
    have h2 : (2 : k) ^ lam.detShift * 2 ^ Formalism.GradedWeylDivisibility.rowDeg m a = 2 ^ lam.w a := by
      have h1' : (2 : k) ^ lam.detShift * 2 ^ Formalism.GradedWeylDivisibility.rowDeg m a * MvPolynomial.coeff m f =
          2 ^ lam.w a * MvPolynomial.coeff m f := by
        rw [mul_assoc]; exact h1
      exact mul_right_cancel₀ hm h1'
    rw [← PI.WGB.natW_add_A lam a, zpow_add₀ two_ne_zero, zpow_natCast, mul_comm ((2 : k) ^ lam.natW a)] at h2
    have h3 : (2 : k) ^ Formalism.GradedWeylDivisibility.rowDeg m a = 2 ^ lam.natW a :=
      mul_left_cancel₀ (zpow_ne_zero _ two_ne_zero) h2
    have h4 : ((2 ^ Formalism.GradedWeylDivisibility.rowDeg m a : ℕ) : k) = ((2 ^ lam.natW a : ℕ) : k) := by
      push_cast; exact h3
    exact Nat.pow_right_injective le_rfl (Nat.cast_injective h4)
  exact GlobalTheory.Alc.hw_line_field k N lam.natW (PI.WGB.natW_anti_A lam) f hf hhom
end GlobalTheory.NablaDensity
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.NablaDensity
variable (k : Type) [Field k] (N : ℕ) (lam : DomWeight N)
theorem schur [CharZero k] (hS : ∀ M : Submodule k (MvPolynomial (Fin N × Fin N) k), M ≤ nablaSq k N lam →
      (∀ g : GL (Fin N) k, ∀ f ∈ M, sqAct k N lam g f ∈ M) → M = ⊥ ∨ M = nablaSq k N lam)
    (ψ : nablaSq k N lam →ₗ[spanAlg k N lam] nablaSq k N lam) :
    ∃ c : k, ∀ v, ψ v = c • v := by
  have hsimp := simple k N lam hS
  have hcomm : ∀ g v, ψ (rho k N lam g v) = rho k N lam g (ψ v) := fun g v =>
    ψ.map_smul (⟨rho k N lam g, rho_mem k N lam g⟩ : spanAlg k N lam) v
  let h0 : nablaSq k N lam := ⟨extremal k N lam, extremal_mem k N lam⟩
  have hwt : ∀ t : Fin N → kˣ, sqAct k N lam (diagGL k N t) (ψ h0 : MvPolynomial (Fin N × Fin N) k) =
      ((∏ a, t a ^ lam.w a : kˣ) : k) • (ψ h0 : MvPolynomial (Fin N × Fin N) k) := by
    intro t
    have e1 : rho k N lam (diagGL k N t) h0 = ((∏ a, t a ^ lam.w a : kˣ) : k) • h0 :=
      Subtype.ext (GlobalTheory.AlgWtF.DDHw.sqAct_diag k N lam t)
    have e2 := hcomm (diagGL k N t) h0
    rw [e1, LinearMap.map_smul_of_tower] at e2
    have e3 := congrArg Subtype.val e2
    exact e3.symm
  obtain ⟨c, hc⟩ := weightLine k N lam _ (ψ h0).2 hwt
  refine ⟨c, fun w => ?_⟩
  let K : Submodule (spanAlg k N lam) (nablaSq k N lam) :=
    { carrier := {w | ψ w = c • w}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at *
        rw [map_add, ha, hb, smul_add]
      zero_mem' := by simp
      smul_mem' := by
        intro a x hx
        simp only [Set.mem_setOf_eq] at *
        rw [map_smul, hx, spanAlg_smul, spanAlg_smul, map_smul] }
  have hK0 : h0 ∈ K := Subtype.ext hc
  have hK : K = ⊤ := by
    rcases IsSimpleOrder.eq_bot_or_eq_top K with h | h
    · exfalso
      have : h0 ∈ (⊥ : Submodule (spanAlg k N lam) (nablaSq k N lam)) := h ▸ hK0
      rw [Submodule.mem_bot] at this
      exact extremal_ne k N lam (congrArg Subtype.val this)
    · exact h
  have : w ∈ K := hK ▸ Submodule.mem_top
  exact this
end GlobalTheory.NablaDensity
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.NablaDensity
variable (k : Type) [Field k] (N : ℕ) (lam : DomWeight N)
theorem mem_spanAlg [CharZero k] (hS : ∀ M : Submodule k (MvPolynomial (Fin N × Fin N) k), M ≤ nablaSq k N lam →
      (∀ g : GL (Fin N) k, ∀ f ∈ M, sqAct k N lam g f ∈ M) → M = ⊥ ∨ M = nablaSq k N lam)
    (φ : Module.End k (nablaSq k N lam)) : φ ∈ spanAlg k N lam := by
  haveI := simple k N lam hS
  haveI := GlobalTheory.WeylDimGL.finiteDimensional_nablaSq k N lam
  let F : Module.End (Module.End (spanAlg k N lam) (nablaSq k N lam)) (nablaSq k N lam) :=
    { toFun := φ
      map_add' := φ.map_add
      map_smul' := by
        intro ψ v
        obtain ⟨c, hc⟩ := schur k N lam hS ψ
        simp only [Module.End.smul_def, RingHom.id_apply, hc, map_smul] }
  classical
  let b := Module.finBasis k (nablaSq k N lam)
  obtain ⟨r, hr⟩ := jacobson_density F (Finset.univ.image b)
  have : (r : Module.End k (nablaSq k N lam)) = φ := by
    apply b.ext
    intro i
    have := hr (b i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [← spanAlg_smul]
    exact this.symm
  exact this ▸ r.2
end GlobalTheory.NablaDensity
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory.NablaDensity
theorem GlobalTheory.NablaDensity.endo_eq_sum_sqAct : ∀ (k : Type) [Field k] [CharZero k] (N : ℕ) (lam : DomWeight N),
    (∀ M : Submodule k (MvPolynomial (Fin N × Fin N) k), M ≤ nablaSq k N lam →
      (∀ g : GL (Fin N) k, ∀ f ∈ M, sqAct k N lam g f ∈ M) → M = ⊥ ∨ M = nablaSq k N lam) →
    ∀ φ : nablaSq k N lam →ₗ[k] nablaSq k N lam, ∃ (s : Finset (GL (Fin N) k)) (c : GL (Fin N) k → k),
      ∀ f : nablaSq k N lam, (φ f : MvPolynomial (Fin N × Fin N) k) = ∑ g ∈ s, c g • sqAct k N lam g f := by
  intro k _ _ N lam hS φ
  have hφ : φ ∈ Subalgebra.toSubmodule (spanAlg k N lam) := mem_spanAlg k N lam hS φ
  rw [spanAlg_toSubmodule, Finsupp.mem_span_range_iff_exists_finsupp] at hφ
  obtain ⟨c, hc⟩ := hφ
  refine ⟨c.support, c, fun f => ?_⟩
  rw [← hc, Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
  rfl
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (k : Type) [Field k] [CharZero k] (N : ℕ) (lam : DomWeight N),
    (∀ M : Submodule k (MvPolynomial (Fin N × Fin N) k), M ≤ nablaSq k N lam →
      (∀ g : GL (Fin N) k, ∀ f ∈ M, sqAct k N lam g f ∈ M) → M = ⊥ ∨ M = nablaSq k N lam) →
    ∀ φ : nablaSq k N lam →ₗ[k] nablaSq k N lam, ∃ (s : Finset (GL (Fin N) k)) (c : GL (Fin N) k → k),
      ∀ f : nablaSq k N lam, (φ f : MvPolynomial (Fin N × Fin N) k) = ∑ g ∈ s, c g • sqAct k N lam g f := by
  first | exact @GlobalTheory.NablaDensity.endo_eq_sum_sqAct | exact GlobalTheory.NablaDensity.endo_eq_sum_sqAct | (intros; apply GlobalTheory.NablaDensity.endo_eq_sum_sqAct <;> assumption)
