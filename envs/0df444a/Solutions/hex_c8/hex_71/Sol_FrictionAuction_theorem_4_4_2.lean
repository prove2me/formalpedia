-- Prove2me | solution 2 for FrictionAuction.theorem_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:24:49.567719+00:00
-- url     : https://prove2.me/submissions/4e5c69ad-f3f7-4fef-95c0-e295eddd8df3

import Theorems.hex_b4.hex_6b.Thm_FrictionAuction_proposition_3_6
import Theorems.hex_0a.hex_fc.Thm_FrictionAuction_active_requirement_after_perturbation
import Theorems.hex_c1.hex_22.Thm_FrictionAuction_theorem_4_5
import Theorems.hex_46.hex_17.Thm_FrictionAuction_theorem_3_10
import Theorems.hex_6c.hex_12.Thm_FrictionAuction_theorem_4_3
open FrictionAuction Finset
private lemma req_spec {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (i : N) (S : Finset M) :
    (∃ x ∈ demand mk i p, req mk i S p = setSum x S) ∧
      ∀ x ∈ demand mk i p, req mk i S p ≤ setSum x S := by
  classical
  have hb (x : M → ℤ) : x ∈ boxFin mk.s ↔ x ∈ box mk.s := by simp [boxFin,FrictionAuction.box,Fintype.mem_piFinset]
  have h0 : (boxFin mk.s).Nonempty := ⟨0,(hb _).2 fun j => ⟨le_rfl,mk.s_nonneg j⟩⟩
  obtain ⟨x,hx,hm⟩ := (boxFin mk.s).exists_max_image (fun x => utility mk i x p) h0
  have hx' : x ∈ demand mk i p := ⟨(hb _).1 hx, fun y hy => hm y ((hb _).2 hy)⟩
  let F := (boxFin mk.s).filter (fun x => x ∈ demand mk i p)
  have hF (y) : y ∈ F ↔ y ∈ demand mk i p := by
    simp only [F,mem_filter,hb,and_iff_right_iff_imp]
    exact fun h => h.1
  have hn : F.Nonempty := ⟨x,(hF _).2 hx'⟩
  have he : req mk i S p = F.inf' hn (fun y => setSum y S) := dif_pos hn
  rw [he]
  obtain ⟨y,hy,hy'⟩ := F.exists_mem_eq_inf' hn (fun y => setSum y S)
  exact ⟨⟨y,(hF _).1 hy,hy'⟩,fun z hz => F.inf'_le _ ((hF _).2 hz)⟩

private lemma supermod {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : ∀ j, 0 ≤ p j) (A B : Finset M) :
    overDemand mk A p + overDemand mk B p ≤ overDemand mk (A ∩ B) p + overDemand mk (A ∪ B) p := by
  classical
  let d : M → ℝ := fun j => if j ∈ A ∩ B then 1 else 0
  have hd j : 0 ≤ d j := by simp [d]; split <;> norm_num
  have supp : posSupp d = A ∩ B := by ext j; by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;> simp [ha,hb,d,posSupp]
  obtain ⟨δ,hδ,H⟩ := active_requirement_after_perturbation mk p d hp hd
  let e := δ/2
  have he : 0 < e := half_pos hδ
  have hsmall := H e he (half_lt_self hδ)
  rw [supp] at hsmall
  have hle : p ≤ p + e • d := fun j => le_add_of_nonneg_right (mul_nonneg he.le (hd j))
  have modular (x : M → ℤ) : setSum x (A ∩ B) + setSum x (A ∪ B) = setSum x A + setSum x B := by
    unfold setSum
    rw [add_comm, sum_union_inter]
  have each (i : N) : req mk i A p + req mk i B p ≤ req mk i (A ∩ B) p + req mk i (A ∪ B) p := by
    let Y := univ \ (A ∪ B)
    have hag j (hj : j ∈ Y) : p j = (p + e • d) j := by
      have h : j ∉ A ∩ B := fun h => (mem_sdiff.mp hj).2 (mem_union_left _ (mem_inter.mp h).1)
      change p j = p j + e * (if j ∈ A ∩ B then 1 else 0)
      rw [if_neg h, mul_zero, add_zero]
    have hc := (proposition_3_6 mk p _ hp hle Y hag i).2.1.2
    have hY : univ \ Y = A ∪ B := by ext; simp [Y]
    rw [hY] at hc
    obtain ⟨x,hx,hit⟩ := (req_spec mk (p + e • d) i (A ∪ B)).1
    obtain ⟨hx0,hI⟩ := hsmall i x hx
    have hA := (req_spec mk p i A).2 x hx0
    have hB := (req_spec mk p i B).2 x hx0
    linarith [modular x]
  unfold overDemand
  linarith [modular mk.s, show (∑ i, req mk i A p) + (∑ i, req mk i B p) ≤
      (∑ i, req mk i (A ∩ B) p) + ∑ i, req mk i (A ∪ B) p by
      simpa [sum_add_distrib] using sum_le_sum (s := univ) (fun i _ => each i)]

theorem solution {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : ∀ j, 0 ≤ p j) (X : Finset M) (d : M → ℝ) (hd : IsAlg2Output mk p X d) :
    LSC mk p d := by
  classical
  let f := fun A => overDemand mk A p
  obtain ⟨A,_,hA⟩ := univ.exists_max_image f univ_nonempty
  let F := univ.filter (fun B => f B = f A)
  have hF (B) : B ∈ F ↔ f B = f A := by simp [F]
  obtain ⟨S,hS,hmin⟩ := F.exists_min_image card ⟨A,(hF _).2 rfl⟩
  have hmax B : f B ≤ f S := ((hF _).1 hS) ▸ hA B (mem_univ _)
  have hXs : IsMinMaxOverDemanded mk p S := by
    refine ⟨hmax,fun B hB => ?_⟩
    have h := supermod mk p hp S B
    change f S + f B ≤ f (S ∩ B) + f (S ∪ B) at h
    have eq : f (S ∩ B) = f S := by linarith [hmax (S ∪ B),hmax (S ∩ B), show f S ≤ f B from hB S]
    have hc := hmin (S ∩ B) ((hF _).2 (eq.trans ((hF _).1 hS)))
    exact (Finset.eq_of_subset_of_card_le inter_subset_left hc) ▸ (inter_subset_right (s₁ := S) (s₂ := B))
  obtain ⟨z,hz,hX,hout⟩ := hd
  obtain ⟨z',hz',_,hform⟩ := (theorem_4_3 mk p hp).2
  obtain rfl : z' = z := le_antisymm (hz'.2 z hz.1) (hz.2 z' hz'.1)
  obtain ⟨t,ht⟩ := hform S hXs
  have hXS : X = S := by rw [hX]; ext j; by_cases hj : j ∈ S <;> simp [ht,hj]
  subst S
  have hnn j : 0 ≤ d j := by rw [hout]; split <;> positivity
  have hsupp : posSupp d = X := by ext j; by_cases hj : j ∈ X <;> simp [posSupp,hout,hj,Real.exp_pos]
  obtain ⟨a,ha,H⟩ := theorem_3_10 mk p d hp hnn X hXs hsupp
  obtain ⟨b,hb,K⟩ := theorem_4_5 mk p hp X hXs _ hz X d ⟨_,hz,hX,hout⟩
  obtain ⟨e,he,he'⟩ := exists_between (lt_min ha hb)
  obtain ⟨H1,H2⟩ := H e he (he'.trans_le (min_le_left ..))
  apply H1.mpr ∘ H2.mpr
  intro Y hY hne
  obtain ⟨τ,hτ,Hτ⟩ := K e he (he'.trans_le (min_le_right ..)) Y hY hne
  obtain ⟨ξ,hξ,hξ'⟩ := exists_between hτ
  let w := fun j => z' j - if j ∈ Y then toLex ((0:ℝ),ξ) else 0
  have hw : IsD2Feasible w := by
    intro j
    by_cases hj : j ∈ Y
    · apply Prod.Lex.le_iff.mpr
      left
      simp [w,ht,hj,hY hj]
    · simpa [w,hj] using hz.1.1 j
  have hlt : d2Obj mk p z' < d2Obj mk p w := by
    apply lt_of_le_of_ne (hz.1.2 _ hw)
    intro eq
    have hminw : IsD2Minimizer mk p w := ⟨hw,fun v hv => eq ▸ hz.1.2 v hv⟩
    obtain ⟨j,hj⟩ := hne
    have h := hz.2 w hminw j
    have hn : (0 : ℝ ×ₗ ℝ) < toLex ((0 : ℝ),ξ) := Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl,hξ⟩)
    exact (not_le.mpr (sub_lt_self (z' j) hn)) (by simpa [w,hj] using h)
  have hpos := lt_of_lt_of_le hlt (Hτ ξ hξ hξ')
  have hlex : toLex ((0:ℝ),ξ * ((setSum mk.s Y : ℝ) - (rankMinTot mk Y (p + e • d) : ℝ))) < 0 := by
    by_contra! hn
    exact hpos.not_ge (sub_le_self _ hn)
  rcases Prod.Lex.lt_iff.mp hlex with h | ⟨_,h⟩
  · exact (lt_irrefl _ h).elim
  · change ξ * _ < 0 at h
    exact_mod_cast sub_neg.mp (neg_of_mul_neg_right h hξ.le)
