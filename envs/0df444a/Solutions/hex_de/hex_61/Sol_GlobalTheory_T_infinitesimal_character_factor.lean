-- Prove2me | solution 1 for GlobalTheory.T.infinitesimal_character_factor
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:06:00.360587+00:00
-- url     : https://prove2.me/submissions/716a9247-5d75-4877-a758-4fcd2aada911

import Mathlib
import Definitions.hex_bf.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitesimalCharacterFactor
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_6d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitesimalCharacterFactorStatement
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_39.hex_06.Thm_Formalism_REAL_generatorTraceCentral_holds
import Theorems.hex_06.hex_db.Thm_GlobalTheory_GKLie_actU_eq
import Theorems.hex_4f.hex_4b.Thm_GlobalTheory_GKLie_etr_intertwine
import Theorems.hex_61.hex_e3.Thm_GlobalTheory_GKLie_gAct_coe
import Theorems.hex_c8.hex_a9.Thm_GlobalTheory_GKLie_gAct_conj_glRel
import Theorems.hex_4c.hex_a9.Thm_GlobalTheory_GKLie_gAct_conj_sum
import Theorems.hex_eb.hex_a7.Thm_GlobalTheory_GKLie_gAct_kconj
import Theorems.hex_76.hex_95.Thm_GlobalTheory_GKLie_gAct_of_mem
import Theorems.hex_f7.hex_ea.Thm_GlobalTheory_GKLie_kRes_coe
import Theorems.hex_d3.hex_28.Thm_GlobalTheory_GKLie_kset_facts
import Theorems.hex_7b.hex_dc.Thm_GlobalTheory_GKModule_isKStableOn_kFinVec
import Theorems.hex_12.hex_45.Thm_GlobalTheory_MatCoefDeriv_Rd_coef
import Theorems.hex_d6.hex_6d.Thm_GlobalTheory_MatCoefDeriv_cpart1_eq
import Theorems.hex_ac.hex_fb.Thm_GlobalTheory_MatCoefDeriv_cpart2_eq
import Theorems.hex_35.hex_0f.Thm_GlobalTheory_Published_Langlands_exists_isHaarSub_nbar
import Theorems.hex_3f.hex_24.Thm_GlobalTheory_SmoothCyclicApprox_smoothVec_of_smoothOnH
import Theorems.hex_26.hex_50.Thm_GlobalTheory_StdInfChar_exists_isKFin_ne_zero
import Theorems.hex_97.hex_e9.Thm_GlobalTheory_StdInfChar_exists_lieSet_add
import Theorems.hex_c8.hex_21.Thm_GlobalTheory_StdInfChar_isGKHom_pow
import Theorems.hex_0c.hex_ff.Thm_GlobalTheory_StdInfChar_isGKSub_ker_range
import Theorems.hex_ea.hex_19.Thm_GlobalTheory_StdInfChar_map_etr
import Theorems.hex_90.hex_04.Thm_GlobalTheory_StdInfChar_ringHom_etr
import Theorems.hex_90.hex_4d.Thm_GlobalTheory_T_elementary_trace_power_cyclic_words
import Theorems.hex_ce.hex_db.Thm_GlobalTheory_recursive_matrixPower_eq_matrix_pow
import Theorems.hex_bf.hex_24.Thm_GlobalTheory_scalarMatrix_mul_algebraMatrix_mul_apply
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
noncomputable section
namespace GlobalTheory.StdInfChar
theorem exists_ker_sup_range {M : Type} [AddCommGroup M] [Module ℂ M] (φ : Module.End ℂ M)
    (S : Submodule ℂ M → Prop) (hS : ∀ i : ℕ, S (LinearMap.range (φ ^ i))) (l : ℕ)
    (hl : ∀ (r : ℕ) (Y : Fin (r + 1) → Submodule ℂ M), (∀ i, S (Y i)) → StrictMono Y → r ≤ l) :
    ∃ N : ℕ, LinearMap.ker (φ ^ (N + 1)) ⊔ LinearMap.range (φ ^ (N + 1)) = ⊤ := by
  have hsucc : ∀ i : ℕ, LinearMap.range (φ ^ (i + 1)) = (LinearMap.range (φ ^ i)).map φ := fun i => by
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.range_comp]
  have hle : ∀ i : ℕ, LinearMap.range (φ ^ (i + 1)) ≤ LinearMap.range (φ ^ i) := fun i => by
    rw [pow_succ, Module.End.mul_eq_comp]
    exact LinearMap.range_comp_le_range _ _
  obtain ⟨N, hN⟩ : ∃ N : ℕ, LinearMap.range (φ ^ (N + 1)) = LinearMap.range (φ ^ N) := by
    by_contra h
    push Not at h
    have ha : StrictAnti fun i : ℕ => LinearMap.range (φ ^ i) :=
      strictAnti_nat_of_succ_lt fun i => lt_of_le_of_ne (hle i) (h i)
    have := hl (l + 1) (fun i => LinearMap.range (φ ^ (l + 1 - i.val))) (fun i => hS _) fun i j hij =>
      ha (by have := j.2; have : i.val < j.val := hij; omega)
    omega
  have hst : ∀ m : ℕ, LinearMap.range (φ ^ (N + m)) = LinearMap.range (φ ^ N) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [← add_assoc, hsucc, ih, ← hsucc, hN]
  refine ⟨N, eq_top_iff.2 fun v _ => ?_⟩
  have : (φ ^ (N + 1)) v ∈ LinearMap.range (φ ^ (N + (N + 2))) := by
    rw [hst, ← hN]; exact ⟨v, rfl⟩
  obtain ⟨w, hw⟩ := this
  refine Submodule.mem_sup.2 ⟨v - (φ ^ (N + 1)) w, ?_, _, ⟨w, rfl⟩, sub_add_cancel _ _⟩
  rw [LinearMap.mem_ker, map_sub, ← hw, ← Module.End.mul_apply, ← pow_add,
    show N + 1 + (N + 1) = N + (N + 2) by omega, sub_self]
end GlobalTheory.StdInfChar
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end GlobalTheory.GKLie
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
section Theta
local notation "θ" => PI.DSInfCharCap.thetaJ ε
end Theta
end GlobalTheory.GKLie
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
section Theta
local notation "θ" => PI.DSInfCharCap.thetaJ ε
end Theta
end GlobalTheory.GKLie
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
section Theta
local notation "θ" => PI.DSInfCharCap.thetaJ ε
end Theta
end GlobalTheory.GKLie
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
section Theta
local notation "θ" => PI.DSInfCharCap.thetaJ ε
end Theta
end GlobalTheory.GKLie
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
section Theta
local notation "θ" => PI.DSInfCharCap.thetaJ ε
end Theta
end GlobalTheory.GKLie
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end GlobalTheory.GKLie
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
section Theta
local notation "θ" => PI.DSInfCharCap.thetaJ ε
end Theta
end GlobalTheory.GKLie
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end GlobalTheory.GKLie
end
end
section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end GlobalTheory.GKLie
end
end
section
open scoped InnerProductSpace
noncomputable section
open Matrix
namespace GlobalTheory.MatCoefDeriv
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem Eab_coef : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), Formalism.QuantumDeterminants.IsCRepOn (Formalism.MainNotions.S.UJset ε) ρ →
    ∀ u : H, Formalism.L2.Theta.SmoothVec (GlobalTheory.SmoothGlob.lieSet ε) ρ u → ∀ (w : H) (f : Matrix (Fin n) (Fin n) ℂ → ℂ),
    (∀ g, Formalism.REAL.inUJ ε g → f g = ⟪w, ρ g u⟫_ℂ) → ∀ (a b : Fin n) (g : Matrix (Fin n) (Fin n) ℂ),
    Formalism.REAL.inUJ ε g → Formalism.REAL.Eab ε a b f g =
      ⟪w, ρ g (PI.DSInfCharCap.dsigC ε ρ (Matrix.single a b 1) u)⟫_ℂ := by
  intro n ε H _ _ ρ hρ u hu w f hf a b g hg
  have h1 := Rd_coef hρ hu w hf (GlobalTheory.GKLie.cre_mem (ε := ε) (Matrix.single a b 1)) hg
  have h2 := Rd_coef hρ hu w hf (GlobalTheory.GKLie.cim_mem (ε := ε) (Matrix.single a b 1)) hg
  unfold Formalism.REAL.Eab Formalism.REAL.Ec PI.DSInfCharCap.dsigC
  rw [cpart1_eq, cpart2_eq]
  unfold GlobalTheory.GKLie.cre at h1
  unfold GlobalTheory.GKLie.cim at h2
  rw [h1, h2, map_add, map_smul, inner_add_right, inner_smul_right]
end GlobalTheory.MatCoefDeriv
end
end
section
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.matrix_coefficient_derivative_formula : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), Formalism.QuantumDeterminants.IsCRepOn (Formalism.MainNotions.S.UJset ε) ρ → ∀ u : H, Formalism.L2.Theta.SmoothVec (GlobalTheory.SmoothGlob.lieSet ε) ρ u → ∀ (w : H) (f : Matrix (Fin n) (Fin n) ℂ → ℂ), (∀ g, Formalism.REAL.inUJ ε g → f g = ⟪w, ρ g u⟫_ℂ) → ∀ (a b : Fin n) (g : Matrix (Fin n) (Fin n) ℂ), Formalism.REAL.inUJ ε g → Formalism.REAL.Eab ε a b f g = ⟪w, ρ g (PI.DSInfCharCap.dsigC ε ρ (Matrix.single a b 1) u)⟫_ℂ := by
  first | exact @GlobalTheory.MatCoefDeriv.Eab_coef | exact GlobalTheory.MatCoefDeriv.Eab_coef | (intros; apply GlobalTheory.MatCoefDeriv.Eab_coef <;> assumption)
end
section
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
namespace GlobalTheory.GKLie
section KPart
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
theorem eword_coef (hρ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) ρ) (hV : IsGKSub ε ρ (kFinVec ε ρ)) (w' : H) :
    ∀ (l : List (Fin n × Fin n)) (u : kFinVec ε ρ) (g : Matrix (Fin n) (Fin n) ℂ), inUJ ε g →
      Eword ε l (fun x => ⟪w', ρ x u⟫_ℂ) g =
        ⟪w', ρ g (((l.map fun ab : Fin n × Fin n => gAct hρ hV (single ab.1 ab.2 1)).prod u : kFinVec ε ρ) : H)⟫_ℂ := by
  intro l
  induction l with
  | nil => intro u g _; simp [Formalism.REAL.Eword]
  | cons p l ih =>
    intro u g hg
    rw [Formalism.REAL.Eword.eq_2]
    beta_reduce
    rw [GlobalTheory.T.matrix_coefficient_derivative_formula n ε H ρ hρ _ (hV.smooth _ ((l.map fun ab : Fin n × Fin n =>
      gAct hρ hV (single ab.1 ab.2 1)).prod u).2) w' _ (fun g' hg' => ih u g' hg') p.1 p.2 g hg]
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, gAct_coe]
end KPart
end GlobalTheory.GKLie
end
end
section
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
namespace GlobalTheory.GKLie
section KPart
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
theorem gelf_coef (hρ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) ρ) (hV : IsGKSub ε ρ (kFinVec ε ρ)) (w' : H) (m : ℕ)
    (v : kFinVec ε ρ) :
    GlobalTheory.Dec.gelf ε m (fun x => ⟪w', ρ x v⟫_ℂ) 1 =
      ⟪w', ((etr (fun a b => gAct hρ hV (single a b 1)) (m + 1) v : kFinVec ε ρ) : H)⟫_ℂ := by
  have h1 : inUJ ε (1 : Matrix (Fin n) (Fin n) ℂ) := by simp [Formalism.REAL.inUJ]
  unfold GlobalTheory.Dec.gelf
  rw [GlobalTheory.T.elementary_trace_power_cyclic_words]
  simp only [eword_coef hρ hV w' _ v 1 h1, hρ.1, ContinuousLinearMap.one_apply, LinearMap.sum_apply,
    Submodule.coe_sum, inner_sum]
end KPart
end GlobalTheory.GKLie
end
end
section
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
namespace GlobalTheory.GKLie
section KPart
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
theorem etr_infChar (hρ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) ρ) (hV : IsGKSub ε ρ (kFinVec ε ρ)) (χ : Fin n → ℂ)
    (hχ : HasInfChar ε χ ρ) (k : ℕ) (v : kFinVec ε ρ) :
    etr (fun a b => gAct hρ hV (single a b 1)) (k + 1) v = gelfVal χ (k + 1) • v := by
  set T := etr (fun a b => gAct hρ hV (single a b 1)) (k + 1) with hT
  have h1 : inUJ ε (1 : Matrix (Fin n) (Fin n) ℂ) := by simp [Formalism.REAL.inUJ]
  have key : ∀ w' : kFinVec ε ρ, ⟪(w' : H), (T v : H)⟫_ℂ = gelfVal χ (k + 1) * ⟪(w' : H), (v : H)⟫_ℂ := by
    intro w'
    have := (hχ v w' v.2 w'.2).2 k 1 h1
    rw [gelf_coef hρ hV] at this
    simpa [hρ.1] using this
  set z : kFinVec ε ρ := T v - gelfVal χ (k + 1) • v with hz
  have hzH : (z : H) = (T v : H) - gelfVal χ (k + 1) • (v : H) := by
    rw [hz, Submodule.coe_sub, Submodule.coe_smul]
  have hzz : ⟪(z : H), (z : H)⟫_ℂ = 0 := by
    conv_lhs => arg 3; rw [hzH]
    rw [inner_sub_right, inner_smul_right, key z, sub_self]
  have h0 : (z : H) = 0 := inner_self_eq_zero.1 hzz
  exact sub_eq_zero.1 (Subtype.ext h0)
end KPart
end GlobalTheory.GKLie
end
end
section
open scoped InnerProductSpace
namespace GlobalTheory
theorem etr_conj_scalar_matrix {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} (E : Fin n → Fin n → A)
    (P : Matrix (Fin n) (Fin n) ℂ) (hP : IsUnit P) (k : ℕ) :
    Formalism.REAL.etr (fun a b => ∑ c, ∑ d, (P c a * P⁻¹ b d) • E c d) k = Formalism.REAL.etr E k := by
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have h1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hd
  have h2 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hd
  set L : Matrix (Fin n) (Fin n) A := (algebraMap ℂ A).mapMatrix P.transpose with hL
  set R : Matrix (Fin n) (Fin n) A := (algebraMap ℂ A).mapMatrix (P⁻¹).transpose with hR
  have hLR : L * R = 1 := by
    rw [hL, hR, ← map_mul, ← Matrix.transpose_mul, h2, Matrix.transpose_one, map_one]
  have hRL : R * L = 1 := by
    rw [hL, hR, ← map_mul, ← Matrix.transpose_mul, h1, Matrix.transpose_one, map_one]
  have hE : Matrix.of (fun a b => ∑ c, ∑ d, (P c a * P⁻¹ b d) • E c d) = L * Matrix.of E * R := by
    ext a b
    rw [hL, hR, scalarMatrix_mul_algebraMatrix_mul_apply]
    rfl
  have hpow : ∀ m : ℕ, (L * Matrix.of E * R) ^ m = L * (Matrix.of E) ^ m * R := by
    intro m
    induction m with
    | zero => simp [hLR]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      calc L * Matrix.of E ^ m * R * (L * Matrix.of E * R)
          = L * Matrix.of E ^ m * (R * L) * Matrix.of E * R := by simp only [mul_assoc]
        _ = L * (Matrix.of E ^ m * Matrix.of E) * R := by rw [hRL]; simp only [mul_assoc, one_mul]
  have hk := recursive_matrixPower_eq_matrix_pow (fun a b => ∑ c, ∑ d, (P c a * P⁻¹ b d) • E c d) k
  rw [hE, hpow, ← recursive_matrixPower_eq_matrix_pow] at hk
  have hent : ∀ a, Formalism.REAL.epow (fun a b => ∑ c, ∑ d, (P c a * P⁻¹ b d) • E c d) k a a
      = ∑ c, ∑ d, (P c a * P⁻¹ a d) • Formalism.REAL.epow E k c d := by
    intro a
    have := congrFun (congrFun hk a) a
    rw [hL, hR, scalarMatrix_mul_algebraMatrix_mul_apply] at this
    exact this
  unfold Formalism.REAL.etr
  simp only [hent]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, h1, Matrix.one_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
end GlobalTheory
end
section
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.gelfandTrace_conj_invertible_scalarMatrix : ∀ {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} (E : Fin n → Fin n → A) (P : Matrix (Fin n) (Fin n) ℂ), IsUnit P → ∀ k : ℕ, Formalism.REAL.etr (fun a b => ∑ c, ∑ d, (P c a * P⁻¹ b d) • E c d) k = Formalism.REAL.etr E k := by
  first | exact @GlobalTheory.etr_conj_scalar_matrix | exact GlobalTheory.etr_conj_scalar_matrix | (intros; apply GlobalTheory.etr_conj_scalar_matrix <;> assumption)
end
section
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
namespace GlobalTheory.GKLie
section Main
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
theorem gAct_conj_etr (hρ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) ρ) (hV : IsGKSub ε ρ (kFinVec ε ρ))
    (P : Matrix (Fin n) (Fin n) ℂ) (hP : IsUnit P) (k : ℕ) :
    etr (fun a b => gAct hρ hV (P * single a b 1 * P⁻¹)) k = etr (fun a b => gAct hρ hV (single a b 1)) k := by
  rw [gAct_conj_sum]
  exact GlobalTheory.T.gelfandTrace_conj_invertible_scalarMatrix (fun a b => gAct hρ hV (single a b 1)) P hP k
end Main
end GlobalTheory.GKLie
end
end
section
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
namespace GlobalTheory.GKLie
section KPart
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
theorem etr_kequiv (hρ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) ρ) (hV : IsGKSub ε ρ (kFinVec ε ρ))
    {κ : Matrix (Fin n) (Fin n) ℂ} (hκ : κ ∈ Kset ε) (k : ℕ) (v w : kFinVec ε ρ) (hw : (w : H) = ρ κ v) :
    ((etr (fun a b => gAct hρ hV (single a b 1)) k w : kFinVec ε ρ) : H) =
      ρ κ ((etr (fun a b => gAct hρ hV (single a b 1)) k v : kFinVec ε ρ) : H) := by
  have hw' : w = kRes hV κ hκ v := Subtype.ext (by rw [hw, kRes_coe])
  have hU : IsUnit κ := (isUnit_iff_isUnit_det κ).2 (isUnit_det_of_left_inverse (kset_facts hκ).1)
  have hint := etr_intertwine (fun a b => gAct hρ hV (single a b 1))
    (fun a b => gAct hρ hV (κ * single a b 1 * κ⁻¹)) (kRes hV κ hκ) (fun a b => gAct_kconj hρ hV hκ _) k
  rw [gAct_conj_etr hρ hV κ hU k] at hint
  rw [hw', ← kRes_coe hV κ hκ, ← Module.End.mul_apply, ← Module.End.mul_apply, hint]
end KPart
end GlobalTheory.GKLie
end
end
section
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
namespace GlobalTheory.GKLie
theorem kFin_glModule : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsAdmRep ε ρ → IsGKSub ε ρ (kFinVec ε ρ) → ∃ A : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ (kFinVec ε ρ), (∀ X ∈ lieSet ε, ∀ v, ((A X v : kFinVec ε ρ) : H) = dRep ρ X v) ∧ (∀ P : Matrix (Fin n) (Fin n) ℂ, IsUnit P → GlRel (fun a b => A (P * Matrix.single a b 1 * P⁻¹)) ∧ ∀ k : ℕ, etr (fun a b => A (P * Matrix.single a b 1 * P⁻¹)) k = etr (fun a b => A (Matrix.single a b 1)) k) ∧ (∀ (p : FreeAlgebra ℂ (Fin n × Fin n)) (v : kFinVec ε ρ), actU ε ρ p (v : H) = ((FreeAlgebra.lift ℂ (fun ab : Fin n × Fin n => A (Matrix.single ab.1 ab.2 1)) p v : kFinVec ε ρ) : H)) ∧ (∀ κ ∈ Kset ε, ∀ (k : ℕ) (v w : kFinVec ε ρ), (w : H) = ρ κ v → ((etr (fun a b => A (Matrix.single a b 1)) k w : kFinVec ε ρ) : H) = ρ κ ((etr (fun a b => A (Matrix.single a b 1)) k v : kFinVec ε ρ) : H)) ∧ ∀ χ : Fin n → ℂ, HasInfChar ε χ ρ → ∀ (k : ℕ) v, etr (fun a b => A (Matrix.single a b 1)) (k + 1) v = gelfVal χ (k + 1) • v := by
  intro n ε H _ _ _ ρ hadm hV
  have hρ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) ρ := hadm.1
  exact ⟨gAct hρ hV, fun X hX v => gAct_of_mem hρ hV hX v,
    fun P hP => ⟨gAct_conj_glRel hρ hV P hP, gAct_conj_etr hρ hV P hP⟩, fun p v => actU_eq hρ hV p v,
    fun κ hκ k v w hw => etr_kequiv hρ hV hκ k v w hw, fun χ hχ k v => etr_infChar hρ hV χ hχ k v⟩
end GlobalTheory.GKLie
end
end
section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.gl_relations_on_k_finite_vectors : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsAdmRep ε ρ → IsGKSub ε ρ (kFinVec ε ρ) → ∃ A : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ (kFinVec ε ρ), (∀ X ∈ lieSet ε, ∀ v, ((A X v : kFinVec ε ρ) : H) = dRep ρ X v) ∧ (∀ P : Matrix (Fin n) (Fin n) ℂ, IsUnit P → GlRel (fun a b => A (P * Matrix.single a b 1 * P⁻¹)) ∧ ∀ k : ℕ, etr (fun a b => A (P * Matrix.single a b 1 * P⁻¹)) k = etr (fun a b => A (Matrix.single a b 1)) k) ∧ (∀ (p : FreeAlgebra ℂ (Fin n × Fin n)) (v : kFinVec ε ρ), actU ε ρ p (v : H) = ((FreeAlgebra.lift ℂ (fun ab : Fin n × Fin n => A (Matrix.single ab.1 ab.2 1)) p v : kFinVec ε ρ) : H)) ∧ (∀ κ ∈ Kset ε, ∀ (k : ℕ) (v w : kFinVec ε ρ), (w : H) = ρ κ v → ((etr (fun a b => A (Matrix.single a b 1)) k w : kFinVec ε ρ) : H) = ρ κ ((etr (fun a b => A (Matrix.single a b 1)) k v : kFinVec ε ρ) : H)) ∧ ∀ χ : Fin n → ℂ, HasInfChar ε χ ρ → ∀ (k : ℕ) v, etr (fun a b => A (Matrix.single a b 1)) (k + 1) v = gelfVal χ (k + 1) • v := by
  first | exact @GlobalTheory.GKLie.kFin_glModule | exact GlobalTheory.GKLie.kFin_glModule | (intros; apply GlobalTheory.GKLie.kFin_glModule <;> assumption)
end
section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
noncomputable section
namespace GlobalTheory.StdInfChar
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
theorem genInfChar_of_isFactor : GlobalTheory.Published.LanglandsClassification → ∀ (n : ℕ) (ε : Fin n → Bool) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (π : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)), IsIrrAdm ε π → (∀ v, IsKFin ε π v → Formalism.QuantumDeterminants.SmoothOnH (Jm ε) (fun g => π g v)) → ∀ χ : Fin n → ℂ, HasInfChar ε χ π → ∀ I : IndModule ε, I.Positive → ∀ Z, IsFactor ε I.ρ Z (kFinVec ε I.ρ) π → (∀ (k : ℕ) v, IsKFin ε I.ρ v → ∃ N : ℕ, actU ε I.ρ ((etr (Egl n) (k + 1) - algebraMap ℂ _ (gelfVal χ (k + 1))) ^ N) v = 0) := by
  intro hL n ε V _ _ _ π hπ hsm χ hχ I hI Z hF k v hv
  obtain ⟨hadm, ⟨l, hl⟩, hGK, -⟩ := hL.1 n ε I
  obtain ⟨ν, hν⟩ := GlobalTheory.Published.Langlands.exists_isHaarSub_nbar I.toDatum
  obtain ⟨-, -, Z₀, -, hZg, hZ₀, hmax, -⟩ := hL.2.1 n ε I hI ν hν
  obtain ⟨-, -, -, T, hT, -, -, hTL⟩ := hF
  have hTm : ∀ w ∈ kFinVec ε I.ρ, T w ∈ kFinVec ε π := fun w hw => hT ▸ Submodule.mem_map_of_mem hw
  have hGK' : IsGKSub ε π (kFinVec ε π) := by
    refine ⟨fun w hw => GlobalTheory.SmoothCyclicApprox.smoothVec_of_smoothOnH
      (IsUnit.of_mul_eq_one _ (Jm_mul_self ε)) (hsm w hw), fun w hw => hw, isKStableOn_kFinVec ε π,
      fun X hX w hw => ?_⟩
    rw [← hT] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    rw [← hTL X hX u hu]
    exact hTm _ (hGK.lieStable X hX u hu)
  obtain ⟨A, hA, hP, hact, hK, -⟩ := GlobalTheory.T.gl_relations_on_k_finite_vectors n ε I.H I.ρ hadm hGK
  obtain ⟨A', hA', -, -, -, hχ'⟩ := GlobalTheory.T.gl_relations_on_k_finite_vectors n ε V π hπ.2.1 hGK'
  set E : Fin n → Fin n → Module.End ℂ (kFinVec ε I.ρ) := fun a b => A (Matrix.single a b 1) with hE
  have hgl : GlRel E := by simpa using (hP 1 isUnit_one).1
  set c := gelfVal χ (k + 1)
  set φ : Module.End ℂ (kFinVec ε I.ρ) := etr E (k + 1) - algebraMap ℂ _ c with hφ
  have hφv : ∀ u, φ u = etr E (k + 1) u - c • u := fun u => by simp [hφ]

  have hcomm : ∀ X u, etr E (k + 1) (A X u) = A X (etr E (k + 1) u) := fun X u => by
    have h1 : A X = ∑ a, ∑ b, X a b • E a b := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single X]
      simp only [map_sum, hE, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
    have h2 := fun a b u => LinearMap.congr_fun (generatorTraceCentral_holds _ n E hgl (k + 1) a b) u
    simp only [Module.End.mul_apply] at h2
    simp only [h1, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, h2]
  have hhom : IsGKHom ε I.ρ I.ρ φ := by
    refine ⟨fun κ hκ u w e => ?_, fun X hX u w e => ?_⟩
    · simp only [hφv, Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, hK κ hκ (k + 1) u w e, e]
    · obtain rfl : w = A X u := Subtype.ext (e.trans (hA X hX u).symm)
      rw [← hA X hX, hφv, hφv, hcomm, map_sub, map_smul]

  let T' : kFinVec ε I.ρ →ₗ[ℂ] kFinVec ε π := T.restrict hTm
  have hTA : ∀ Y u, T' (A Y u) = A' Y (T' u) := fun Y u => by
    have h1 : ∀ X ∈ lieSet ε, T' (A X u) = A' X (T' u) := fun X hX => Subtype.ext (by
      rw [hA' X hX]
      change T (A X u) = dRep π X (T u)
      rw [hA X hX, hTL X hX _ u.2])
    obtain ⟨X₁, h₁, X₂, h₂, rfl⟩ := exists_lieSet_add ε Y
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1 _ h₁, h1 _ h₂]
  have hTφ : ∀ u, T' (φ u) = 0 := fun u => by
    rw [hφv, map_sub, map_smul, map_etr T' (fun a b u => hTA _ u), hχ' χ hχ, sub_self]
  obtain ⟨N, hN⟩ := exists_ker_sup_range φ (fun Y => IsGKSub ε I.ρ (Y.map (kFinVec ε I.ρ).subtype))
    (fun i => (isGKSub_ker_range hGK (isGKHom_pow hhom i)).2) l fun r Y hY hm =>
      hl r _ hY ((Submodule.map_strictMono_of_injective (kFinVec ε I.ρ).injective_subtype).comp hm)
  obtain ⟨hker, hran⟩ := isGKSub_ker_range hGK (isGKHom_pow hhom (N + 1))
  have hran' : (LinearMap.range (φ ^ (N + 1))).map (kFinVec ε I.ρ).subtype ≤ Z₀ := by
    refine (hmax _ hran).resolve_left fun e => ?_
    haveI := hπ.1
    obtain ⟨s, hs0, hs⟩ := exists_isKFin_ne_zero hπ.2.1.1 hπ.2.1.2.1
    have : s ∈ (kFinVec ε I.ρ).map T := hT ▸ hs
    obtain ⟨u, hu, rfl⟩ := this
    rw [← e] at hu
    obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := hu
    rw [pow_succ'] at hs0
    exact hs0 (congrArg Subtype.val (hTφ _))
  have hker' : (LinearMap.ker (φ ^ (N + 1))).map (kFinVec ε I.ρ).subtype = kFinVec ε I.ρ := by
    refine (hmax _ hker).resolve_right fun e => hZ₀ (le_antisymm (fun w hw => hZg.kFin w hw) ?_)
    have := sup_le e hran'
    rwa [← Submodule.map_sup, hN, Submodule.map_subtype_top] at this
  refine ⟨N + 1, ?_⟩
  have hv' : v ∈ (LinearMap.ker (φ ^ (N + 1))).map (kFinVec ε I.ρ).subtype := hker'.symm ▸ hv
  obtain ⟨u, hu, rfl⟩ := hv'
  rw [Submodule.subtype_apply, hact, map_pow, map_sub, AlgHom.commutes]
  have := ringHom_etr (FreeAlgebra.lift ℂ (fun ab : Fin n × Fin n => A (Matrix.single ab.1 ab.2 1))).toRingHom
    (Egl n) (k + 1)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Egl, FreeAlgebra.lift_ι_apply] at this
  erw [this]
  exact congrArg Subtype.val (LinearMap.mem_ker.1 hu)
end GlobalTheory.StdInfChar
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
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.Published.LanglandsClassification → ∀ (n : ℕ) (ε : Fin n → Bool) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (π : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)), IsIrrAdm ε π → (∀ v, IsKFin ε π v → Formalism.QuantumDeterminants.SmoothOnH (Jm ε) (fun g => π g v)) → ∀ χ : Fin n → ℂ, HasInfChar ε χ π → ∀ I : IndModule ε, I.Positive → ∀ Z, IsFactor ε I.ρ Z (kFinVec ε I.ρ) π → (∀ (k : ℕ) v, IsKFin ε I.ρ v → ∃ N : ℕ, actU ε I.ρ ((etr (Egl n) (k + 1) - algebraMap ℂ _ (gelfVal χ (k + 1))) ^ N) v = 0) := by
  first | exact @GlobalTheory.StdInfChar.genInfChar_of_isFactor | exact GlobalTheory.StdInfChar.genInfChar_of_isFactor | (intros; apply GlobalTheory.StdInfChar.genInfChar_of_isFactor <;> assumption)
