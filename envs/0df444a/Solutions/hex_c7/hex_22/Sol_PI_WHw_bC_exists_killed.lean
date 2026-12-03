-- Prove2me | solution 1 for PI.WHw.bC_exists_killed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:02:43.09837+00:00
-- url     : https://prove2.me/submissions/0e151c2c-6d48-4a09-a5ca-ba03e8c0d1a0

import Definitions.hex_7a.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightIrreducible_ClosedEqNablaC
import Definitions.hex_b1.hex_61.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LGradedLemmas
import Definitions.hex_b5.hex_15.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LHwinLemmas
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_0d.hex_a8.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQRowDivAdj
import Definitions.hex_59.hex_4e.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LFocksLemmas
import Definitions.hex_be.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightIrreducible_BCRowGenMonomial
import Theorems.hex_42.hex_81.Thm_PI_WHw_bC_graded
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


section
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.REAL
noncomputable section
namespace PI.WHw
private theorem isWeightedHomogeneous_coeff_rowGen_X_fst_weight {r n : ℕ} (a b : Fin r) (v : Fin r × Fin n) (k : ℕ) :
    IsWeightedHomogeneous (fun v : Fin r × Fin n => ((v.1 : ℕ) : ℤ))
      ((rowGen ℂ a b (X v)).coeff k) (((v.1 : ℕ) : ℤ) + (k : ℤ) * (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ))) := by
  simp only [rowGen, MvPolynomial.aeval_X]
  have hX : ∀ u : Fin r × Fin n, IsWeightedHomogeneous (fun v : Fin r × Fin n => ((v.1 : ℕ) : ℤ))
      (X u : MvPolynomial (Fin r × Fin n) ℂ) ((u.1 : ℕ) : ℤ) :=
    fun u => MvPolynomial.isWeightedHomogeneous_X ℂ _ u
  have h0 : ∀ e : ℤ, IsWeightedHomogeneous (fun v : Fin r × Fin n => ((v.1 : ℕ) : ℤ))
      (0 : MvPolynomial (Fin r × Fin n) ℂ) e :=
    fun e => MvPolynomial.isWeightedHomogeneous_zero ℂ _ e
  by_cases hb : v.1 = b
  · rw [if_pos hb, Polynomial.X_mul_C, Polynomial.C_mul_X_eq_monomial, Polynomial.coeff_add,
      Polynomial.coeff_C, Polynomial.coeff_monomial]
    by_cases hk0 : k = 0
    · subst hk0
      simpa using hX v
    · by_cases hk1 : k = 1
      · subst hk1
        have e : ((v.1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) * (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) = ((a : ℕ) : ℤ) := by
          rw [hb]
          push_cast
          ring
        rw [e]
        simpa using hX (a, v.2)
      · rw [if_neg hk0, if_neg (Ne.symm hk1), add_zero]
        exact h0 _
  · rw [if_neg hb, add_zero, Polynomial.coeff_C]
    by_cases hk0 : k = 0
    · subst hk0
      simpa using hX v
    · rw [if_neg hk0]
      exact h0 _
private theorem isWeightedHomogeneous_coeff_mul_fst_weight {r n : ℕ} (c : ℤ)
    (F G : Polynomial (MvPolynomial (Fin r × Fin n) ℂ)) (d e : ℤ)
    (hF : ∀ k : ℕ, IsWeightedHomogeneous (fun v : Fin r × Fin n => ((v.1 : ℕ) : ℤ)) (F.coeff k) (d + (k : ℤ) * c))
    (hG : ∀ k : ℕ, IsWeightedHomogeneous (fun v : Fin r × Fin n => ((v.1 : ℕ) : ℤ)) (G.coeff k) (e + (k : ℤ) * c)) :
    ∀ k : ℕ, IsWeightedHomogeneous (fun v : Fin r × Fin n => ((v.1 : ℕ) : ℤ)) ((F * G).coeff k) (d + e + (k : ℤ) * c) := by
  intro k
  rw [Polynomial.coeff_mul]
  first
    | (apply MvPolynomial.IsWeightedHomogeneous.sum
       intro x hx
       have hx' : x.1 + x.2 = k := by simpa using hx
       have e1 : d + e + (k : ℤ) * c = (d + (x.1 : ℤ) * c) + (e + (x.2 : ℤ) * c) := by
         rw [← hx']
         push_cast
         ring
       rw [e1]
       exact (hF x.1).mul (hG x.2))
    | (rw [← MvPolynomial.mem_weightedHomogeneousSubmodule]
       refine Submodule.sum_mem _ fun x hx => ?_
       rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
       have hx' : x.1 + x.2 = k := by simpa using hx
       have e1 : d + e + (k : ℤ) * c = (d + (x.1 : ℤ) * c) + (e + (x.2 : ℤ) * c) := by
         rw [← hx']
         push_cast
         ring
       rw [e1]
       exact (hF x.1).mul (hG x.2))
private theorem isWeightedHomogeneous_coeff_rowGen_monomial {r n : ℕ} (a b : Fin r) (m : Fin r × Fin n →₀ ℕ) (c0 : ℂ) :
    ∀ k : ℕ, IsWeightedHomogeneous (fun v : Fin r × Fin n => ((v.1 : ℕ) : ℤ)) ((rowGen ℂ a b (monomial m c0)).coeff k)
      (Finsupp.weight (fun v : Fin r × Fin n => ((v.1 : ℕ) : ℤ)) m + (k : ℤ) * (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ))) := by
  induction m using Finsupp.induction
  next =>
    intro k
    have hC : rowGen ℂ a b (monomial 0 c0 : MvPolynomial (Fin r × Fin n) ℂ) =
        Polynomial.C (MvPolynomial.C c0) := by
      rw [MvPolynomial.monomial_zero']
      first
        | simp [rowGen, MvPolynomial.aeval_C]
        | rfl
    rw [hC, Polynomial.coeff_C]
    by_cases hk : k = 0
    · subst hk
      simpa using MvPolynomial.isWeightedHomogeneous_C (fun v : Fin r × Fin n => ((v.1 : ℕ) : ℤ)) c0
    · rw [if_neg hk]
      exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ _
  next v e m _ _ ih =>
    intro k
    rw [MvPolynomial.monomial_single_add, map_mul, map_pow]
    have hw : Finsupp.weight (fun v : Fin r × Fin n => ((v.1 : ℕ) : ℤ)) (Finsupp.single v e + m) =
        (e : ℤ) * ((v.1 : ℕ) : ℤ) + Finsupp.weight (fun v : Fin r × Fin n => ((v.1 : ℕ) : ℤ)) m := by
      simp [map_add, Finsupp.weight_apply, Finsupp.sum_single_index, nsmul_eq_mul]
    rw [hw]
    have hpow : ∀ j : ℕ, ∀ k : ℕ, IsWeightedHomogeneous (fun v : Fin r × Fin n => ((v.1 : ℕ) : ℤ))
        (((rowGen ℂ a b (X v)) ^ j).coeff k) ((j : ℤ) * ((v.1 : ℕ) : ℤ) + (k : ℤ) * (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ))) := by
      intro j
      induction j with
      | zero =>
        intro k
        rw [pow_zero, Polynomial.coeff_one]
        by_cases hk : k = 0
        · subst hk
          simpa using MvPolynomial.isWeightedHomogeneous_one ℂ (fun v : Fin r × Fin n => ((v.1 : ℕ) : ℤ))
        · rw [if_neg hk]
          exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ _
      | succ j ihj =>
        intro k
        rw [pow_succ]
        have h := isWeightedHomogeneous_coeff_mul_fst_weight (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) _ _ ((j : ℤ) * ((v.1 : ℕ) : ℤ)) ((v.1 : ℕ) : ℤ) ihj
          (isWeightedHomogeneous_coeff_rowGen_X_fst_weight a b v) k
        rw [show ((j + 1 : ℕ) : ℤ) * ((v.1 : ℕ) : ℤ) + (k : ℤ) * (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) =
          (j : ℤ) * ((v.1 : ℕ) : ℤ) + ((v.1 : ℕ) : ℤ) + (k : ℤ) * (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) by push_cast; ring]
        exact h
    exact isWeightedHomogeneous_coeff_mul_fst_weight (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) _ _ _ _ (hpow e) ih k
private theorem isWeightedHomogeneous_rowDiv {r n : ℕ} (a b : Fin r) (p : MvPolynomial (Fin r × Fin n) ℂ) (d : ℤ)
    (hp : IsWeightedHomogeneous (fun v : Fin r × Fin n => ((v.1 : ℕ) : ℤ)) p d) (k : ℕ) :
    IsWeightedHomogeneous (fun v : Fin r × Fin n => ((v.1 : ℕ) : ℤ)) (rowDiv ℂ a b k p) (d + (k : ℤ) * (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ))) := by
  classical
  rw [MvPolynomial.as_sum p]
  unfold rowDiv
  rw [map_sum, Polynomial.finset_sum_coeff]
  first
    | (apply MvPolynomial.IsWeightedHomogeneous.sum
       intro x hx
       have hmd : Finsupp.weight (fun v : Fin r × Fin n => ((v.1 : ℕ) : ℤ)) x = d := hp (MvPolynomial.mem_support_iff.mp hx)
       rw [← hmd]
       exact isWeightedHomogeneous_coeff_rowGen_monomial a b x _ k)
    | (rw [← MvPolynomial.mem_weightedHomogeneousSubmodule]
       refine Submodule.sum_mem _ fun x hx => ?_
       rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
       have hmd : Finsupp.weight (fun v : Fin r × Fin n => ((v.1 : ℕ) : ℤ)) x = d := hp (MvPolynomial.mem_support_iff.mp hx)
       rw [← hmd]
       exact isWeightedHomogeneous_coeff_rowGen_monomial a b x _ k)
end PI.WHw
end
end

set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.REAL
noncomputable section
open PI PI.WHw
namespace PI.WHw
theorem _root_.solution {r n : ℕ}
    (M : Submodule ℂ (MvPolynomial (Fin r × Fin n) ℂ)) (hM : RowDivClosed M) (hne : M ≠ ⊥) :
    ∃ v ∈ M, v ≠ 0 ∧ ∀ a b : Fin r, a < b → ∀ k : ℕ, 1 ≤ k → rowDiv ℂ a b k v = 0 := by
  classical
  have hnn : ∀ (p : MvPolynomial (Fin r × Fin n) ℂ) (e : ℤ), IsWeightedHomogeneous (fun v : Fin r × Fin n => ((v.1 : ℕ) : ℤ)) p e →
      p ≠ 0 → 0 ≤ e := by
    intro p e hp hp0
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hp0
    rw [← hp hm, Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_nonneg fun v _ => nsmul_nonneg (by show (0 : ℤ) ≤ ((v.1 : ℕ) : ℤ); positivity) _
  have main : ∀ N : ℕ, ∀ g ∈ M, g ≠ 0 → IsWeightedHomogeneous (fun v : Fin r × Fin n => ((v.1 : ℕ) : ℤ)) g (N : ℤ) →
      ∃ v ∈ M, v ≠ 0 ∧ ∀ a b : Fin r, a < b → ∀ k : ℕ, 1 ≤ k → rowDiv ℂ a b k v = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro g hgM hg0 hgN
      by_cases hk : ∀ a b : Fin r, a < b → ∀ k : ℕ, 1 ≤ k → rowDiv ℂ a b k g = 0
      · exact ⟨g, hgM, hg0, hk⟩
      · push_neg at hk
        obtain ⟨a, b, hab, k, hk1, hne⟩ := hk
        have hh := isWeightedHomogeneous_rowDiv a b g _ hgN k
        have h0 := hnn _ _ hh hne
        have hab' : (a : ℕ) < b := hab
        set s : ℤ := (k : ℤ) * (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) with hs
        have hneg : s ≤ -1 := by
          have h1 : (1 : ℤ) ≤ k := by exact_mod_cast hk1
          have h2 : (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) ≤ -1 := by omega
          rw [hs]
          nlinarith
        have hlt : ((((N : ℤ) + s).toNat : ℕ) : ℤ) < (N : ℤ) := by
          rw [Int.toNat_of_nonneg h0]
          omega
        refine ih (((N : ℤ) + s).toNat) (by exact_mod_cast hlt) _ (hM a b k g hgM) hne ?_
        rw [Int.toNat_of_nonneg h0]
        exact hh
  have hL : ∀ m : Fin r × Fin n →₀ ℕ, Finsupp.weight (fun v : Fin r × Fin n => ((v.1 : ℕ) : ℤ)) m =
      ∑ i : Fin r, ((i : ℕ) : ℤ) * ((Finsupp.weight (rowW r n) m i : ℕ) : ℤ) := by
    intro m
    simp only [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply, rowW, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [Pi.single_apply] <;> ring
  obtain ⟨f, hfM, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨m0, hm0⟩ := MvPolynomial.ne_zero_iff.mp hf0
  have hg0M : weightedHomogeneousComponent (rowW r n) (Finsupp.weight (rowW r n) m0) f ∈ M :=
    bC_graded M hM f hfM _
  have hg0c : coeff m0 (weightedHomogeneousComponent (rowW r n) (Finsupp.weight (rowW r n) m0) f) =
      coeff m0 f := by
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos rfl]
  have hg0ne : weightedHomogeneousComponent (rowW r n) (Finsupp.weight (rowW r n) m0) f ≠ 0 := by
    intro h
    apply hm0
    rw [← hg0c, h, MvPolynomial.coeff_zero]
  have hg0h : IsWeightedHomogeneous (fun v : Fin r × Fin n => ((v.1 : ℕ) : ℤ))
      (weightedHomogeneousComponent (rowW r n) (Finsupp.weight (rowW r n) m0) f)
      (Finsupp.weight (fun v : Fin r × Fin n => ((v.1 : ℕ) : ℤ)) m0) := by
    intro m hm
    rw [MvPolynomial.coeff_weightedHomogeneousComponent] at hm
    split_ifs at hm with h
    · rw [hL, hL, h]
    · exact absurd rfl hm
  have hnn0 := hnn _ _ hg0h hg0ne
  exact main (Finsupp.weight (fun v : Fin r × Fin n => ((v.1 : ℕ) : ℤ)) m0).toNat _ hg0M hg0ne (by rw [Int.toNat_of_nonneg hnn0]; exact hg0h)
end PI.WHw
