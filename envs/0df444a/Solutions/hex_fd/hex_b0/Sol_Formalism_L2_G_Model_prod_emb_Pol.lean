-- Prove2me | solution 1 for Formalism.L2.G.Model.prod_emb_Pol
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T06:54:45.484167+00:00
-- url     : https://prove2.me/submissions/2d0fe717-3526-4e97-9fd9-e3861fe1318b

import Definitions.hex_95.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterB
import Definitions.hex_5b.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_PolynomialThetaProduct
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open MvPolynomial
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility

section
variable {S : Type} [Fintype S] [DecidableEq S] {R : Type} [CommRing R] {k : ℕ}

theorem aux_mem_Pol (d : S → ℕ) (F : MvPolynomial (S × Fin k) R) :
    F ∈ Pol R k d ↔ ∀ m ∈ F.support, ∀ i, ∑ c : Fin k, m (i, c) = d i := by
  unfold Pol
  rw [mem_restrictSupport_iff]
  exact Iff.rfl

theorem aux_Pol_mul {a b : S → ℕ} {P Q : MvPolynomial (S × Fin k) R} (hP : P ∈ Pol R k a) (hQ : Q ∈ Pol R k b) :
    P * Q ∈ Pol R k (a + b) := by
  rw [aux_mem_Pol] at hP hQ ⊢
  intro m hm i
  classical
  have := MvPolynomial.support_mul P Q hm
  rw [Finset.mem_add] at this
  obtain ⟨x, hx, y, hy, rfl⟩ := this
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, hP x hx i, hQ y hy i, Pi.add_apply]

theorem aux_Pol_one : (1 : MvPolynomial (S × Fin k) R) ∈ Pol R k (0 : S → ℕ) := by
  rw [aux_mem_Pol]
  intro m hm i
  classical
  have h1 : (1 : MvPolynomial (S × Fin k) R) = monomial 0 1 := rfl
  rw [h1] at hm
  have h2 := support_monomial_subset hm
  rw [Finset.mem_singleton] at h2
  subst h2
  simp

theorem aux_Pol_prod {J : Type*} (s : Finset J) (δ : J → S → ℕ) (q : J → MvPolynomial (S × Fin k) R)
    (h : ∀ i ∈ s, q i ∈ Pol R k (δ i)) : ∏ i ∈ s, q i ∈ Pol R k (∑ i ∈ s, δ i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (aux_Pol_one (S := S) (R := R) (k := k))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact aux_Pol_mul (h a (Finset.mem_insert_self _ _)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem aux_Pol_X (i : S) (c : Fin k) : (X (i, c) : MvPolynomial (S × Fin k) R) ∈ Pol R k (Pi.single i 1) := by
  rw [aux_mem_Pol]
  intro m hm j
  have h2 := support_monomial_subset hm
  rw [Finset.mem_singleton] at h2
  subst h2
  by_cases hj : j = i
  · subst hj
    rw [Pi.single_eq_same, Finset.sum_eq_single c]
    · rw [Finsupp.single_eq_same]
    · intro b _ hb
      rw [Finsupp.single_eq_of_ne]
      intro e; exact hb (Prod.mk.inj e).2
    · intro h; exact absurd (Finset.mem_univ c) h
  · rw [Pi.single_eq_of_ne hj]
    refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [Finsupp.single_eq_of_ne]
    intro e; exact hj (Prod.mk.inj e).1

theorem aux_Pol_pow {a : S → ℕ} {P : MvPolynomial (S × Fin k) R} (hP : P ∈ Pol R k a) (n : ℕ) :
    P ^ n ∈ Pol R k (n • a) := by
  induction n with
  | zero => simpa using (aux_Pol_one (S := S) (R := R) (k := k))
  | succ n ih => rw [pow_succ, succ_nsmul]; exact aux_Pol_mul ih hP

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
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
variable {S : Type} [Fintype S] [DecidableEq S]
theorem _root_.solution {R : Type} [CommRing R] {k : ℕ} (d : S → ℕ) (P : S → MvPolynomial (Fin k) R)
    (hP : ∀ s, P s ∈ Hd R k (d s)) : ∏ s, embS R s (P s) ∈ Pol R k d  := by
  have key : ∀ s, embS R s (P s) ∈ Pol R k (Pi.single s (d s)) := by
    intro s
    rw [aux_mem_Pol]
    intro m hm j
    unfold embS at hm
    have hinj : Function.Injective (fun c : Fin k => (s, c)) := fun a b e => (Prod.mk.inj e).2
    classical
    rw [support_rename_of_injective hinj, Finset.mem_image] at hm
    obtain ⟨μ, hμ, rfl⟩ := hm
    have hd : ∑ c, μ c = d s := by
      have := hP s
      unfold Hd at this
      rw [mem_restrictSupport_iff] at this
      exact this hμ
    by_cases hj : j = s
    · subst hj
      rw [Pi.single_eq_same, ← hd]
      exact Finset.sum_congr rfl (fun c _ => Finsupp.mapDomain_apply hinj μ c)
    · rw [Pi.single_eq_of_ne hj]
      refine Finset.sum_eq_zero (fun c _ => ?_)
      apply Finsupp.mapDomain_notin_range
      rintro ⟨c', e⟩
      exact hj (Prod.mk.inj e).1.symm
  have := aux_Pol_prod Finset.univ (fun s => Pi.single s (d s)) (fun s => embS R s (P s)) (fun s _ => key s)
  rwa [Finset.univ_sum_single] at this

