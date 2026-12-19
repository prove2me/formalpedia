-- Prove2me | solution 1 for DerivativeChainClusterEscape.persistent_cluster_escape_fraction
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:46:07.062229+00:00
-- url     : https://prove2.me/submissions/7b0f403e-e3c1-460a-97ca-1b0f21fb83b2

import Mathlib
import Definitions.hex_62.hex_e0.Def_DerivativeChainAnalytic_ClusterEscapeStatements
import Definitions.hex_fe.hex_74.Def_DerivativeChainAnalytic_PrefixLawsStatements
import Definitions.hex_eb.hex_1f.Def_DerivativeChain_root_probability
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
namespace DerivativeChainClusterEscape
end DerivativeChainClusterEscape
namespace DerivativeChainPrivate
end DerivativeChainPrivate

section
open scoped BigOperators Polynomial

noncomputable section

namespace DerivativeChain


theorem rootProbability_nonneg (P : ℂ[X]) (z : ℂ) (w : P.roots.toFinset) :
    0 ≤ rootProbability P z w := by
  exact div_nonneg (P.derivRootWeight_nonneg z w)
    (Finset.sum_nonneg fun v _ => P.derivRootWeight_nonneg z v)

theorem sum_rootProbability {P : ℂ[X]} (hP : 0 < P.degree) (z : ℂ) :
    ∑ w : P.roots.toFinset, rootProbability P z w = 1 := by
  classical
  simp only [rootProbability, ← Finset.sum_div, Finset.sum_coe_sort]
  exact div_self (Polynomial.sum_derivRootWeight_pos hP z).ne'

end DerivativeChain



open scoped BigOperators Polynomial

noncomputable section

namespace DerivativeChainPrivate


end DerivativeChainPrivate


end

section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial
namespace DerivativeChainClusterEscape
noncomputable section

theorem root_multiset_sum {M : Type} [AddCommMonoid M] (P : ℂ[X]) (f : ℂ → M) :
    (P.roots.map f).sum = ∑ w ∈ P.roots.toFinset, P.rootMultiplicity w • f w := by
  simpa only [Polynomial.count_roots] using Finset.sum_multiset_map_count P.roots f

theorem multiset_filtered_sum {M : Type} [AddCommMonoid M] (s : Multiset ℂ)
    (f : ℂ → M) (A : ℂ → Prop) [DecidablePred A] :
    ((s.filter A).map f).sum=(s.map (fun w => if A w then f w else 0)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : A a <;> simp [ha,ih]

theorem root_multiset_filtered_sum {M : Type} [AddCommMonoid M] (P : ℂ[X])
    (f : ℂ → M) (A : ℂ → Prop) [DecidablePred A] :
    ((P.roots.filter A).map f).sum =
      ∑ w : P.roots.toFinset, if A (w:ℂ) then P.rootMultiplicity (w:ℂ) • f (w:ℂ) else 0 := by
  rw [multiset_filtered_sum,root_multiset_sum]
  simp only [smul_ite,smul_zero]
  exact (Finset.sum_coe_sort P.roots.toFinset
    (fun w : ℂ => if A w then P.rootMultiplicity w • f w else 0)).symm

theorem inverse_square_normalizer (P : ℂ[X]) (x : ℂ) (hx : P.eval x ≠ 0) :
    (∑ w ∈ P.roots.toFinset, P.derivRootWeight x w)=inverseSquareSum P.roots x := by
  rw [inverseSquareSum,root_multiset_sum]
  apply Finset.sum_congr rfl
  intro w _
  simp only [Polynomial.derivRootWeight,if_neg hx,nsmul_eq_mul,norm_sub_rev x w,div_eq_mul_inv]

theorem inverse_square_sum_positive (P : ℂ[X]) (hP : 0 < P.degree) (x : ℂ)
    (hx : P.eval x ≠ 0) : 0 < inverseSquareSum P.roots x := by
  have h := Polynomial.sum_derivRootWeight_pos hP x
  rwa [inverse_square_normalizer P x hx] at h

theorem root_probability_nonstationary (P : ℂ[X]) (x : ℂ) (hx : P.eval x ≠ 0)
    (w : P.roots.toFinset) :
    DerivativeChain.rootProbability P x w =
      ((P.rootMultiplicity (w:ℂ):ℝ)/‖(w:ℂ)-x‖^2)/inverseSquareSum P.roots x := by
  rw [DerivativeChain.rootProbability,inverse_square_normalizer P x hx,
    Polynomial.derivRootWeight,if_neg hx,norm_sub_rev x (w:ℂ)]

theorem root_probability_stationary (P : ℂ[X]) (hP : P ≠ 0) (x : ℂ)
    (hx : P.eval x=0) (w : P.roots.toFinset) :
    DerivativeChain.rootProbability P x w = if (w:ℂ)=x then 1 else 0 := by
  have hmem : x ∈ P.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hx)
  simp [DerivativeChain.rootProbability,Polynomial.derivRootWeight,hx,Pi.single_apply,
    Function.update_apply,hmem,eq_comm]

theorem nonstationary_root_distance_pos (P : ℂ[X]) (x : ℂ) (hx : P.eval x ≠ 0)
    (w : ℂ) (hw : w ∈ P.roots) : 0 < ‖w-x‖ := by
  apply norm_pos_iff.mpr
  intro he
  have hwe : w=x := sub_eq_zero.mp he
  have hroot := (Polynomial.mem_roots'.mp hw).2
  rw [hwe] at hroot
  exact hx hroot

noncomputable def outerMass (P : ℂ[X]) (x c : ℂ) (ε : ℝ) : ℝ :=
  ∑ w : P.roots.toFinset, if ε < ‖(w:ℂ)-c‖ then DerivativeChain.rootProbability P x w else 0

theorem outerMass_nonstationary (P : ℂ[X]) (x c : ℂ) (ε : ℝ) (hx : P.eval x ≠ 0) :
    outerMass P x c ε =
      inverseSquareSum (P.roots.filter (fun w => ε < ‖w-c‖)) x / inverseSquareSum P.roots x := by
  rw [outerMass,inverseSquareSum,root_multiset_filtered_sum]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w _
  split_ifs <;> simp [root_probability_nonstationary P x hx,nsmul_eq_mul,div_eq_mul_inv]

end
end DerivativeChainClusterEscape

end

section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial
namespace DerivativeChainClusterEscape
noncomputable section

theorem inverseSquareSum_filter_le (s : Multiset ℂ) (x : ℂ) (A : ℂ → Prop) [DecidablePred A] :
    inverseSquareSum (s.filter A) x ≤ inverseSquareSum s x := by
  rw [inverseSquareSum,multiset_filtered_sum,inverseSquareSum]
  apply Multiset.sum_map_le_sum_map
  intro w _
  split_ifs
  · rfl
  · positivity

theorem positive_inner_degree (P : ℂ[X]) (c : ℂ) (ε : ℝ)
    (hk : 0 < (innerRoots P c ε).card) : 0 < P.degree := by
  have hcard : (innerRoots P c ε).card ≤ P.roots.card :=
    Multiset.card_le_card (Multiset.filter_le _ _)
  apply Polynomial.natDegree_pos_iff_degree_pos.mp
  rw [(IsAlgClosed.splits P).natDegree_eq_card_roots]
  exact hk.trans_le hcard

theorem inner_inverse_square_lower (P : ℂ[X]) (x c : ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hx : ‖x-c‖ ≤ ε) (hnonstat : P.eval x ≠ 0) :
    ((innerRoots P c ε).card:ℝ) ≤ 4*ε^2*inverseSquareSum (innerRoots P c ε) x := by
  have hpoint (w : ℂ) (hw : w ∈ innerRoots P c ε) :
      (1:ℝ) ≤ 4*ε^2*(‖w-x‖^2)⁻¹ := by
    have hm := Multiset.mem_filter.mp hw
    have hd : 0 < ‖w-x‖ := nonstationary_root_distance_pos P x hnonstat w hm.1
    have ht : ‖w-x‖ ≤ 2*ε := by
      have hh : ‖w-x‖ ≤ ‖w-c‖+‖c-x‖ := by simpa only [dist_eq_norm] using dist_triangle w c x
      rw [norm_sub_rev c x] at hh
      linarith [hm.2]
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
    have hs := pow_le_pow_left₀ (norm_nonneg (w-x)) ht 2
    nlinarith
  have hs := Multiset.sum_map_le_sum_map (s := innerRoots P c ε) (fun _ => (1:ℝ))
    (fun w => 4*ε^2*(‖w-x‖^2)⁻¹) hpoint
  simpa [inverseSquareSum,Multiset.sum_map_mul_left,nsmul_eq_mul] using hs

theorem outer_inverse_square_upper (P : ℂ[X]) (x c : ℂ) (ε G : ℝ)
    (hgap : ε < G) (hx : ‖x-c‖ ≤ ε) (hsep : SeparatedRoots P c ε G) :
    inverseSquareSum (outerRoots P c ε) x ≤ ((outerRoots P c ε).card:ℝ)/(G-ε)^2 := by
  have hΔ : 0 < G-ε := by linarith
  have hpoint (w : ℂ) (hw : w ∈ outerRoots P c ε) :
      (‖w-x‖^2)⁻¹ ≤ 1/(G-ε)^2 := by
    have hm := Multiset.mem_filter.mp hw
    have hG := hsep w hm.1 hm.2
    have ht : ‖w-c‖ ≤ ‖w-x‖+‖x-c‖ := by simpa only [dist_eq_norm] using dist_triangle w x c
    have hd : G-ε ≤ ‖w-x‖ := by linarith
    simpa only [one_div] using one_div_le_one_div_of_le (sq_pos_of_pos hΔ)
      (pow_le_pow_left₀ hΔ.le hd 2)
  have hs := Multiset.sum_map_le_sum_map (s := outerRoots P c ε)
    (fun w => (‖w-x‖^2)⁻¹) (fun _ => 1/(G-ε)^2) hpoint
  simpa [inverseSquareSum,nsmul_eq_mul,div_eq_mul_inv] using hs

theorem outerMass_stationary_zero (P : ℂ[X]) (hP : P ≠ 0) (x c : ℂ) (ε : ℝ)
    (hx : ‖x-c‖ ≤ ε) (hroot : P.eval x=0) : outerMass P x c ε=0 := by
  rw [outerMass]
  apply Finset.sum_eq_zero
  intro w _
  by_cases ho : ε < ‖(w:ℂ)-c‖
  · rw [if_pos ho,root_probability_stationary P hP x hroot w]
    have hne : (w:ℂ) ≠ x := by intro he; rw [he] at ho; linarith
    rw [if_neg hne]
  · rw [if_neg ho]

theorem separated_outer_mass_bound (P : ℂ[X]) (x c : ℂ) (ε G : ℝ)
    (hε : 0 ≤ ε) (hgap : ε < G) (hx : ‖x-c‖ ≤ ε)
    (hsep : SeparatedRoots P c ε G) (hk : 0 < (innerRoots P c ε).card) :
    outerMass P x c ε ≤ 4*((outerRoots P c ε).card:ℝ)*ε^2/
      (((innerRoots P c ε).card:ℝ)*(G-ε)^2) := by
  have hP := positive_inner_degree P c ε hk
  have hkR : (0:ℝ) < (innerRoots P c ε).card := by exact_mod_cast hk
  have hΔ : 0 < G-ε := by linarith
  by_cases hroot : P.eval x=0
  · have hP0 : P ≠ 0 := by intro he; simp [he] at hP
    rw [outerMass_stationary_zero P hP0 x c ε hx hroot]
    positivity
  · have hS := inverse_square_sum_positive P hP x hroot
    have hinner := inner_inverse_square_lower P x c ε hε hx hroot
    have hle := inverseSquareSum_filter_le P.roots x (fun w => ‖w-c‖ ≤ ε)
    have htotal : ((innerRoots P c ε).card:ℝ) ≤ 4*ε^2*inverseSquareSum P.roots x :=
      hinner.trans (mul_le_mul_of_nonneg_left hle (by positivity))
    have houter := outer_inverse_square_upper P x c ε G hgap hx hsep
    have hcross := (le_div_iff₀ (sq_pos_of_pos hΔ)).mp houter
    rw [outerMass_nonstationary P x c ε hroot]
    change inverseSquareSum (outerRoots P c ε) x / inverseSquareSum P.roots x ≤ _
    apply (div_le_div_iff₀ hS (mul_pos hkR (sq_pos_of_pos hΔ))).mpr
    have h1 := mul_le_mul_of_nonneg_left hcross hkR.le
    have h2 := mul_le_mul_of_nonneg_left htotal (Nat.cast_nonneg (outerRoots P c ε).card)
    nlinarith only [h1,h2]

end
end DerivativeChainClusterEscape

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial
namespace DerivativeChainClusterEscape
noncomputable section
attribute [local instance] Classical.propDecidable

theorem traceMass_nonneg (P : ℕ → ℂ[X]) (x : ℂ) (n : ℕ) (i : RootTraces P n) :
    0 ≤ traceMass P x n i := by
  induction n with
  | zero => norm_num [traceMass]
  | succ n ih => exact mul_nonneg (ih i.1) (DerivativeChain.rootProbability_nonneg _ _ _)

theorem traceMass_total (P : ℕ → ℂ[X]) (x : ℂ) (n : ℕ)
    (hdegree : ∀ j<n, 0 < (P (j+1)).degree) :
    (∑ i : RootTraces P n, traceMass P x n i)=1 := by
  induction n with
  | zero => simp [RootTraces,traceMass]
  | succ n ih =>
    change (∑ ij : RootTraces P n × (P (n+1)).roots.toFinset,
      traceMass P x n ij.1*DerivativeChain.rootProbability (P (n+1))
        (tracePath P x n ij.1 (Fin.last n)) ij.2)=1
    simp only [Fintype.sum_prod_type,← Finset.mul_sum,DerivativeChain.sum_rootProbability (hdegree n (by omega)),mul_one]
    exact ih (fun j hj => hdegree j (by omega))

theorem traceEscaped_iff (P : ℕ → ℂ[X]) (x c : ℂ) (ε : ℝ) (n : ℕ) (i : RootTraces P n) :
    traceEscaped P x c ε n i ↔ ∃ j, ε < ‖tracePath P x n i j-c‖ := by
  induction n with
  | zero => simp [traceEscaped,tracePath]
  | succ n ih =>
    constructor
    · intro h
      rcases h with h|h
      · obtain ⟨j,hj⟩ := (ih i.1).mp h
        exact ⟨j.castSucc,by simpa only [tracePath,Fin.snoc_castSucc] using hj⟩
      · exact ⟨Fin.last (n+1),by simpa only [tracePath,Fin.snoc_last] using h⟩
    · rintro ⟨j,hj⟩
      induction j using Fin.lastCases with
      | last => exact Or.inr (by simpa only [tracePath,Fin.snoc_last] using hj)
      | cast j => exact Or.inl ((ih i.1).mpr ⟨j,by simpa only [tracePath,Fin.snoc_castSucc] using hj⟩)

end
end DerivativeChainClusterEscape

end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial
namespace DerivativeChainClusterEscape
noncomputable section
attribute [local instance] Classical.propDecidable

theorem trace_endpoint_inside (P : ℕ → ℂ[X]) (x c : ℂ) (ε : ℝ) (n : ℕ)
    (i : RootTraces P n) (hi : ¬traceEscaped P x c ε n i) :
    ‖tracePath P x n i (Fin.last n)-c‖ ≤ ε := by
  by_contra h
  exact hi ((traceEscaped_iff P x c ε n i).mpr ⟨Fin.last n,lt_of_not_ge h⟩)

theorem escape_probability_succ (P : ℕ → ℂ[X]) (x c : ℂ) (ε : ℝ) (n : ℕ)
    (hdegree : 0 < (P (n+1)).degree) :
    escapeProbability P x c ε (n+1) = escapeProbability P x c ε n +
      ∑ i : RootTraces P n, traceMass P x n i *
        (if traceEscaped P x c ε n i then 0 else
          outerMass (P (n+1)) (tracePath P x n i (Fin.last n)) c ε) := by
  rw [escapeProbability,escapeProbability,← Finset.sum_add_distrib]
  simp only [RootTraces,Fintype.sum_prod_type,traceMass,traceEscaped]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : traceEscaped P x c ε n i
  · simp only [hi,true_or,ite_true,mul_one,mul_zero,add_zero,← Finset.mul_sum,
      DerivativeChain.sum_rootProbability hdegree]
  · simp only [hi,false_or,ite_false,mul_zero,zero_add,outerMass]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs <;> simp

theorem escape_probability_step_bound (P : ℕ → ℂ[X]) (x c : ℂ) (ε : ℝ) (n : ℕ)
    (hdegree : ∀ j<n+1, 0 < (P (j+1)).degree) (β : ℝ) (hβ : 0 ≤ β)
    (hlocal : ∀ i : RootTraces P n, ¬traceEscaped P x c ε n i →
      outerMass (P (n+1)) (tracePath P x n i (Fin.last n)) c ε ≤ β) :
    escapeProbability P x c ε (n+1) ≤ escapeProbability P x c ε n+β := by
  rw [escape_probability_succ P x c ε n (hdegree n (by omega))]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ i : RootTraces P n, traceMass P x n i * β := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (traceMass_nonneg P x n i)
      split_ifs with hi
      · exact hβ
      · exact hlocal i hi
    _ = β := by rw [← Finset.sum_mul,traceMass_total P x n (fun j hj => hdegree j (by omega)),one_mul]

theorem escape_probability_sum_bound (P : ℕ → ℂ[X]) (x c : ℂ) (ε : ℝ) (n : ℕ)
    (hx : ‖x-c‖ ≤ ε) (hdegree : ∀ j<n, 0 < (P (j+1)).degree)
    (β : ℕ → ℝ) (hβ : ∀ j<n, 0 ≤ β j)
    (hlocal : ∀ j<n, ∀ i : RootTraces P j, ¬traceEscaped P x c ε j i →
      outerMass (P (j+1)) (tracePath P x j i (Fin.last j)) c ε ≤ β j) :
    escapeProbability P x c ε n ≤ ∑ j ∈ Finset.range n, β j := by
  induction n with
  | zero => simp [escapeProbability,traceEscaped,not_lt_of_ge hx]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (escape_probability_step_bound P x c ε n hdegree (β n) (hβ n (by omega))
      (hlocal n (by omega))).trans (add_le_add
        (ih (fun j hj => hdegree j (by omega)) (fun j hj => hβ j (by omega))
          (fun j hj => hlocal j (by omega))) le_rfl)

end
end DerivativeChainClusterEscape

end

section
set_option autoImplicit false
open scoped BigOperators
namespace DerivativeChainClusterEscape

theorem cluster_harmonic_bound (k J : ℕ) (hJ : J ≤ k) :
    clusterHarmonic k J ≤ (J:ℝ)/((k-J+1:ℕ):ℝ) := by
  have hs : 0 < ((k-J+1:ℕ):ℝ) := by positivity
  have hterm (q : ℕ) (hq : q ∈ Finset.Icc (k-J+1) k) :
      (q:ℝ)⁻¹ ≤ (((k-J+1:ℕ):ℝ))⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hs
      (by exact_mod_cast (Finset.mem_Icc.mp hq).1)
  have hcard : (Finset.Icc (k-J+1) k).card=J := by rw [Nat.card_Icc]; omega
  calc
    _ ≤ ∑ _q ∈ Finset.Icc (k-J+1) k, (((k-J+1:ℕ):ℝ))⁻¹ := Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.sum_const,hcard]; simp only [nsmul_eq_mul,div_eq_mul_inv]

theorem cluster_harmonic_fraction (k J : ℕ) (hJ : J ≤ k) (θ : ℝ)
    (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hconsume : (J:ℝ) ≤ θ*(k:ℝ)) :
    clusterHarmonic k J ≤ θ/(1-θ) := by
  apply (cluster_harmonic_bound k J hJ).trans
  apply (div_le_div_iff₀ (by positivity : 0 < ((k-J+1:ℕ):ℝ)) (by linarith : 0 < 1-θ)).mpr
  rw [Nat.cast_add,Nat.cast_sub hJ,Nat.cast_one]
  nlinarith

theorem cluster_harmonic_index_sum (k J : ℕ) (hJ : J ≤ k) :
    (∑ j ∈ Finset.range J, (((k-J+j+1:ℕ):ℝ))⁻¹)=clusterHarmonic k J := by
  have hs : Finset.Icc (k-J+1) k=Finset.Ico (k-J+1) (k+1) := by
    ext q
    simp only [Finset.mem_Icc,Finset.mem_Ico]
    omega
  rw [clusterHarmonic,hs,Finset.sum_Ico_eq_sum_range,show k+1-(k-J+1)=J by omega]
  apply Finset.sum_congr rfl
  intro j _
  rw [show k-J+1+j=k-J+j+1 by omega]

end DerivativeChainClusterEscape

end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial
namespace DerivativeChainClusterEscape
noncomputable section

theorem persistent_parent_data (p : ℂ[X]) (c : ℂ) (ε G : ℝ) (k r J : ℕ)
    (hJ : J≤k) (hpersist : PersistentCluster p c ε G k r J) (j : ℕ) (hj : j<J) :
    (innerRoots (outwardRow p J (j+1)) c ε).card=k-J+j+1 ∧
      (outerRoots (outwardRow p J (j+1)) c ε).card=r ∧
      SeparatedRoots (outwardRow p J (j+1)) c ε G ∧
      0<(outwardRow p J (j+1)).degree := by
  obtain ⟨hinner,houter,hsep⟩ := hpersist (J-(j+1)) (by omega)
  have hi : (innerRoots (outwardRow p J (j+1)) c ε).card=k-J+j+1 := by
    simpa only [outwardRow,show k-(J-(j+1))=k-J+j+1 by omega] using hinner
  exact ⟨hi,houter,hsep,positive_inner_degree _ c ε (by rw [hi]; omega)⟩

theorem persistent_cluster_escape (p : ℂ[X]) (x c : ℂ) (ε G : ℝ) (k r J : ℕ)
    (hε : 0≤ε) (hgap : ε<G) (hJ : J≤k) (hx : ‖x-c‖≤ε)
    (hpersist : PersistentCluster p c ε G k r J) :
    escapeProbability (outwardRow p J) x c ε J ≤
      (4*(r:ℝ)*ε^2/(G-ε)^2)*clusterHarmonic k J := by
  let A : ℝ := 4*(r:ℝ)*ε^2/(G-ε)^2
  have hA : 0≤A := by dsimp [A]; positivity
  have hb := escape_probability_sum_bound (outwardRow p J) x c ε J hx
    (fun j hj => (persistent_parent_data p c ε G k r J hJ hpersist j hj).2.2.2)
    (fun j => A*(((k-J+j+1:ℕ):ℝ))⁻¹)
    (fun j _ => mul_nonneg hA (by positivity)) (by
      intro j hj i hi
      obtain ⟨hinner,houter,hsep,_⟩ := persistent_parent_data p c ε G k r J hJ hpersist j hj
      have hbound := separated_outer_mass_bound (outwardRow p J (j+1))
        (tracePath (outwardRow p J) x j i (Fin.last j)) c ε G hε hgap
        (trace_endpoint_inside _ x c ε j i hi) hsep (by rw [hinner]; omega)
      rw [hinner,houter] at hbound
      convert hbound using 1 <;> dsimp [A] <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring)
  simpa only [← Finset.mul_sum,cluster_harmonic_index_sum k J hJ] using hb

end
end DerivativeChainClusterEscape

end

section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial
namespace DerivativeChainClusterEscape
noncomputable section
attribute [local instance] Classical.propDecidable

theorem persistent_cluster_escape_fraction (p : ℂ[X]) (x c : ℂ) (ε G : ℝ)
    (k r J : ℕ) (hε : 0≤ε) (hgap : ε<G) (hJ : J≤k) (hx : ‖x-c‖≤ε)
    (hpersist : PersistentCluster p c ε G k r J) (θ : ℝ)
    (hθ : 0≤θ) (hθ1 : θ<1) (hconsume : (J:ℝ)≤θ*(k:ℝ)) :
    escapeProbability (outwardRow p J) x c ε J≤
      (4*(r:ℝ)*ε^2/(G-ε)^2)*(θ/(1-θ)) :=
  (persistent_cluster_escape p x c ε G k r J hε hgap hJ hx hpersist).trans
    (mul_le_mul_of_nonneg_left (cluster_harmonic_fraction k J hJ θ hθ hθ1 hconsume) (by positivity))

end
end DerivativeChainClusterEscape

end

set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial
open DerivativeChainClusterEscape

theorem solution (p : ℂ[X]) (x c : ℂ) (ε G : ℝ)
    (k r J : ℕ) (hε : 0≤ε) (hgap : ε<G) (hJ : J≤k) (hx : ‖x-c‖≤ε)
    (hpersist : PersistentCluster p c ε G k r J) (θ : ℝ)
    (hθ : 0≤θ) (hθ1 : θ<1) (hconsume : (J:ℝ)≤θ*(k:ℝ)) :
    escapeProbability (outwardRow p J) x c ε J≤
      (4*(r:ℝ)*ε^2/(G-ε)^2)*(θ/(1-θ)) := by
  exact DerivativeChainClusterEscape.persistent_cluster_escape_fraction p x c ε G k r J hε hgap hJ hx hpersist θ hθ hθ1 hconsume
