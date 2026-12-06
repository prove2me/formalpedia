-- Prove2me | solution 1 for ssc_d1_packet_factorization
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:47.524415+00:00
-- url     : https://prove2.me/submissions/3ebbc6a8-3457-48e4-b38f-e36a6472eb53

import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fintype.BigOperators


theorem solution {R κ : Type} [CommSemiring R] [Fintype κ] {σ : κ → Type}
    (Q : ∀ t, MvPolynomial (σ t) R) (β : (Σ t, σ t) →₀ ℕ) :
    (Finset.univ.prod (fun t => MvPolynomial.rename (Sigma.mk t) (Q t))).coeff β =
      Finset.univ.prod (fun t => (Q t).coeff (β.split t)) := by
  classical
  let pool := fun t => insert (β.split t) (Q t).support
  let Choices := (t : κ) → ↥(pool t)
  let chosen : Choices := fun t => ⟨β.split t,Finset.mem_insert_self ..⟩
  let joined := fun x : Choices => Finset.univ.sum (fun t => (x t).val.mapDomain (Sigma.mk t))
  have readAt (x : Choices) (t : κ) (v : σ t) : joined x ⟨t,v⟩=(x t).val v := by
    dsimp only [joined]
    rw [Finsupp.finsetSum_apply,Finset.sum_eq_single t]
    · apply Finsupp.mapDomain_apply
      intro u v h
      simpa using h
    · intro b _ ne
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨u,eq⟩
      exact ne (congrArg Sigma.fst eq)
    · simp
  have matched (x : Choices) : joined x=β ↔ x=chosen := by
    constructor
    · intro eq
      funext t
      apply Subtype.ext
      ext v
      exact (readAt x t v).symm.trans (DFunLike.congr_fun eq ⟨t,v⟩)
    · rintro rfl
      ext ⟨t,v⟩
      exact readAt chosen t v
  have expand (t : κ) : MvPolynomial.rename (Sigma.mk t) (Q t) =
      Finset.univ.sum (fun a : ↥(pool t) => MvPolynomial.monomial (a.val.mapDomain (Sigma.mk t)) ((Q t).coeff a.val)) := by
    have poolSum : (pool t).sum (fun x => MvPolynomial.monomial x ((Q t).coeff x)) = Q t := by
      unfold pool
      by_cases hm : β.split t ∈ (Q t).support
      · simp [Finset.insert_eq_of_mem hm,MvPolynomial.support_sum_monomial_coeff]
      · simp [hm,MvPolynomial.notMem_support_iff.mp hm,MvPolynomial.support_sum_monomial_coeff]
    calc
      _ = MvPolynomial.rename (Sigma.mk t) ((pool t).sum (fun x => MvPolynomial.monomial x ((Q t).coeff x))) := congrArg _ poolSum.symm
      _ = (pool t).sum (fun x => MvPolynomial.monomial (x.mapDomain (Sigma.mk t)) ((Q t).coeff x)) := by
        simp only [map_sum,MvPolynomial.rename_monomial]
      _ = _ := (Finset.sum_attach (pool t) (fun x => MvPolynomial.monomial (x.mapDomain (Sigma.mk t)) ((Q t).coeff x))).symm
  simp_rw [expand]
  rw [Fintype.prod_sum,MvPolynomial.coeff_sum]
  have term (x : Choices) : (Finset.univ.prod (fun t =>
      MvPolynomial.monomial ((x t).val.mapDomain (Sigma.mk t)) ((Q t).coeff (x t).val))).coeff β =
      if x=chosen then Finset.univ.prod (fun t => (Q t).coeff (x t).val) else 0 := by
    rw [← MvPolynomial.monomial_sum_prod,MvPolynomial.coeff_monomial]
    change (if joined x=β then _ else _) = _
    simp only [matched]
  simp_rw [term]
  simp [chosen]
