-- Prove2me | solution 1 for DeliberationMatching.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:17:18.110385+00:00
-- url     : https://prove2.me/submissions/251c4190-560b-447f-b010-e71d5f007bd9

import Mathlib
import Definitions.hex_19.hex_f6.Def_DeliberationMatching_Coupling

set_option autoImplicit false

open DeliberationMatching

open scoped Classical
noncomputable section

private abbrev Law := ℝ →₀ ℝ
private abbrev Pt := ℝ × ℝ
private abbrev Weight := Pt → ℝ
private abbrev Plan := ℝ × Weight
private def box (P Q : Law) := P.support ×ˢ Q.support
private def cap (s : Finset Pt) : ℝ := ((s.sup fun p => ‖p.1 + p.2‖₊ : NNReal) : ℝ)
private def cost (R : ℝ) (P Q : Law) (b : ℝ) (p : Pt) : ℝ :=
  p.1 + (R + 1) * p.2 + R * max (max ((lawSupNorm P + p.1) / 2) ((lawSupNorm Q - p.2) / 2))
    ((b + p.1 - p.2) / 2)
private def total (s : Finset Pt) (m z : Weight) := ∑ p ∈ s, m p * z p
private def row (x : ℝ) (p : Pt) : ℝ := if p.1 = x then 1 else 0
private def col (y : ℝ) (p : Pt) : ℝ := if p.2 = y then 1 else 0
private def good (P Q : Law) (t : Plan) : Prop :=
  0 ≤ t.1 ∧ t.1 ≤ cap (box P Q) ∧ (∀ p, 0 ≤ t.2 p) ∧
  (∀ p, p ∉ box P Q → t.2 p = 0) ∧ (∀ p, t.2 p = 0 ∨ |p.1 + p.2| ≤ t.1) ∧
  (∀ x, total (box P Q) t.2 (row x) = P x) ∧ (∀ y, total (box P Q) t.2 (col y) = Q y)

private lemma cap_ge {s : Finset Pt} {p : Pt} (hp : p ∈ s) : |p.1 + p.2| ≤ cap s := by
  have h := Finset.le_sup (f := fun j : Pt => ‖j.1 + j.2‖₊) hp
  simpa [Real.norm_eq_abs] using (show (‖p.1 + p.2‖₊ : ℝ) ≤ cap s from h)

private lemma cap_le {s : Finset Pt} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ p ∈ s, |p.1 + p.2| ≤ b) : cap s ≤ b := by
  change (s.sup fun p => ‖p.1 + p.2‖₊ : NNReal) ≤ (⟨b, hb⟩ : NNReal)
  apply Finset.sup_le
  intro p hp
  change (‖p.1 + p.2‖₊ : ℝ) ≤ b
  simpa [Real.norm_eq_abs] using h p hp

private lemma in_box {P Q : Law} {π : Pt →₀ ℝ} (hπ : IsCoupling P Q π) :
    π.support ⊆ box P Q := by
  intro p hp
  have hpos : 0 < π p := lt_of_le_of_ne (hπ.1 p) (Finsupp.mem_support_iff.mp hp).symm
  have aux (f : Pt → ℝ) : 0 < π.sum (fun q m => if f q = f p then m else 0) := by
    apply Finset.sum_pos'
    · intro q _; dsimp only; split <;> [exact hπ.1 q; exact le_rfl]
    · exact ⟨p,hp,by simpa using hpos⟩
  apply Finset.mem_product.mpr
  simp only [Finsupp.mem_support_iff, ← hπ.2.1, ← hπ.2.2]
  exact ⟨(aux Prod.fst).ne', (aux Prod.snd).ne'⟩

private lemma to_good {P Q : Law} {π : Pt →₀ ℝ} (hπ : IsCoupling P Q π) :
    good P Q (cap π.support, π) := by
  have hs := in_box hπ
  refine ⟨by unfold cap; positivity, cap_le (by unfold cap; positivity) (fun _ hp => cap_ge (hs hp)),
    hπ.1, fun p hp => Classical.byContradiction fun he => hp (hs (Finsupp.mem_support_iff.mpr he)), ?_, ?_, ?_⟩
  · intro p
    by_cases h : π p = 0
    · exact .inl h
    · exact .inr (cap_ge (Finsupp.mem_support_iff.mpr h))
  · intro x
    have hx := hπ.2.1 x
    rw [Finsupp.sum_of_support_subset _ hs _ (by simp)] at hx
    simpa [total, row, mul_ite] using hx
  · intro y
    have hy := hπ.2.2 y
    rw [Finsupp.sum_of_support_subset _ hs _ (by simp)] at hy
    simpa [total, col, mul_ite] using hy

private lemma product_good {P Q : Law} (hP : IsFinDist P) (hQ : IsFinDist Q) :
    good P Q (cap (box P Q), fun p => P p.1 * Q p.2) := by
  have ho (p : Pt) (h : p ∉ box P Q) : P p.1 * Q p.2 = 0 := by
    contrapose! h
    exact Finset.mem_product.mpr ⟨Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul h),
      Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul h)⟩
  have hp : ∑ i ∈ P.support, P i = 1 := hP.2
  have hq : ∑ j ∈ Q.support, Q j = 1 := hQ.2
  refine ⟨by unfold cap; positivity, le_rfl, fun p => mul_nonneg (hP.1 _) (hQ.1 _), ho, ?_, ?_, ?_⟩
  · intro p
    by_cases h : p ∈ box P Q
    · exact .inr (cap_ge h)
    · exact .inl (ho p h)
  · intro x
    simp only [total, box, Finset.sum_product, row, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, ← Finset.mul_sum, hq]
    by_cases hx : P x = 0 <;> simp [Finsupp.mem_support_iff, hx]
  · intro y
    simp only [total, box, Finset.sum_product, col, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, ← Finset.sum_mul, hp]
    by_cases hy : Q y = 0 <;> simp [Finsupp.mem_support_iff, hy]

private lemma compact_good (P Q : Law) : IsCompact {t : Plan | good P Q t} := by
  have hc : IsClosed {t : Plan | good P Q t} := by
    simp only [good, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_or]
    refine IsClosed.inter (isClosed_le continuous_const (by fun_prop)) ?_
    refine IsClosed.inter (isClosed_le (by fun_prop) continuous_const) ?_
    refine IsClosed.inter (isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)) ?_
    refine IsClosed.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const) ?_
    refine IsClosed.inter (isClosed_iInter fun _ => IsClosed.union (isClosed_eq (by fun_prop)
      continuous_const) (isClosed_le continuous_const (by fun_prop))) ?_
    unfold total
    exact IsClosed.inter (isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const)
      (isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const)
  apply (isCompact_Icc (a := (0 : Plan)) (b := (cap (box P Q), fun p => P p.1))).of_isClosed_subset hc
  intro t h
  change good P Q t at h
  obtain ⟨hb,hb',hn,ho,-,hr,-⟩ := h
  refine ⟨⟨hb,hn⟩, hb', ?_⟩
  intro p
  change t.2 p ≤ P p.1
  rw [← hr]
  by_cases hp : p ∈ box P Q
  · have hh := Finset.single_le_sum (s := box P Q) (f := fun q => t.2 q * row p.1 q)
      (fun q _ => mul_nonneg (hn q) (by unfold row; split <;> norm_num)) hp
    simpa [total, row] using hh
  · rw [ho p hp]
    exact Finset.sum_nonneg fun q _ => mul_nonneg (hn q) (by unfold row; split <;> norm_num)

private def delta (p : Pt) (x : ℝ) (q : Pt) : ℝ := if q = p then x else 0

private lemma delta_sum (s : Finset Pt) (z : Weight) {p : Pt} (hp : p ∈ s) (d : ℝ) :
    total s (delta p d) z = d * z p := by simp [total, delta, ite_mul, hp]

private lemma tot_add (s : Finset Pt) (m n z : Weight) :
    total s (m+n) z = total s m z + total s n z := by
  simp only [total, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma tot_sub (s : Finset Pt) (m n z : Weight) :
    total s (m-n) z = total s m z - total s n z := by
  simp only [total, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma swap_plan (P Q : Law) (t : Plan) (ht : good P Q t)
    (p q : Pt) (hp : 0 < t.2 p) (hq : 0 < t.2 q) (hx : p.1 < q.1) (hy : p.2 < q.2) :
    ∃ m : Weight, good P Q (t.1,m) ∧ ∃ d : ℝ, 0 < d ∧ ∀ z : Weight,
      total (box P Q) m z = total (box P Q) t.2 z +
        d * (z (p.1,q.2) + z (q.1,p.2) - z p - z q) := by
  obtain ⟨hb,hb',hn,ho,hbnd,hr,hc⟩ := ht
  have hpi : p ∈ box P Q := Classical.byContradiction fun h => hp.ne' (ho p h)
  have hqi : q ∈ box P Q := Classical.byContradiction fun h => hq.ne' (ho q h)
  let a := (p.1,q.2)
  let b := (q.1,p.2)
  have hai : a ∈ box P Q := Finset.mem_product.mpr
    ⟨(Finset.mem_product.mp hpi).1, (Finset.mem_product.mp hqi).2⟩
  have hbi : b ∈ box P Q := Finset.mem_product.mpr
    ⟨(Finset.mem_product.mp hqi).1, (Finset.mem_product.mp hpi).2⟩
  have hne : p ≠ q := fun e => hx.ne (congrArg Prod.fst e)
  let d := min (t.2 p) (t.2 q)
  have hd : 0 < d := lt_min hp hq
  have hd₁ : d ≤ t.2 p := min_le_left _ _
  have hd₂ : d ≤ t.2 q := min_le_right _ _
  let m := t.2 + delta a d + delta b d - delta p d - delta q d
  have eq (z : Weight) : total (box P Q) m z = total (box P Q) t.2 z +
      d * (z a + z b - z p - z q) := by
    simp only [m, tot_add, tot_sub, delta_sum _ _ hai, delta_sum _ _ hbi,
      delta_sum _ _ hpi, delta_sum _ _ hqi]
    ring
  refine ⟨m, ⟨hb,hb',?_,?_,?_,?_,?_⟩,d,hd,eq⟩
  · intro u
    have hnn (z : Pt) : 0 ≤ delta z d u := by unfold delta; split <;> linarith
    have hle : delta p d u + delta q d u ≤ t.2 u := by
      by_cases h : u = p
      · subst u; simpa [delta,hne] using hd₁
      by_cases h' : u = q
      · subst u; simpa [delta,h] using hd₂
      simpa [delta,h,h'] using hn u
    change 0 ≤ m u
    simp only [m, Pi.sub_apply, Pi.add_apply]
    linarith only [hnn a, hnn b, hle]
  · intro u hu
    have ne (z : Pt) (hz : z ∈ box P Q) : u ≠ z := fun h => hu (h.symm ▸ hz)
    simp [m, delta, ne _ hai, ne _ hbi, ne _ hpi, ne _ hqi, ho u hu]
  · intro u
    have hpl := (hbnd p).resolve_left hp.ne'
    have hql := (hbnd q).resolve_left hq.ne'
    by_cases h : u = a
    · right; rw [h]; unfold a; simp only [abs_le];
      constructor <;> linarith [(abs_le.mp hpl).1,(abs_le.mp hql).2]
    by_cases h' : u = b
    · right; rw [h']; unfold b; simp only [abs_le];
      constructor <;> linarith [(abs_le.mp hpl).1,(abs_le.mp hql).2]
    by_cases hp' : u = p
    · right; rw [hp']; exact hpl
    by_cases hq' : u = q
    · right; rw [hq']; exact hql
    simpa [m,delta,h,h',hp',hq'] using hbnd u
  · intro x
    change total _ m _ = _
    rw [eq,hr]; simp [row,a,b] <;> ring
  · intro y
    change total _ m _ = _
    rw [eq,hc]; simp [col,a,b] <;> ring

private lemma crossed_cost (R : ℝ) (hR : 0 < R) (P Q : Law) (b : ℝ) (p q : Pt)
    (hx : p.1 < q.1) (hy : p.2 < q.2) :
    cost R P Q b (p.1,q.2) + cost R P Q b (q.1,p.2) ≤ cost R P Q b p + cost R P Q b q := by
  let H := fun x y => max (max ((lawSupNorm P + x) / 2) ((lawSupNorm Q - y) / 2)) ((b + x - y) / 2)
  have h : H p.1 q.2 + H q.1 p.2 ≤ H p.1 p.2 + H q.1 q.2 := by
    have bnd (x y) := max_le_iff.mp (le_refl (H x y))
    obtain ⟨hu,hv⟩ := bnd p.1 p.2
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hu
    obtain ⟨hu',hv'⟩ := bnd q.1 q.2
    obtain ⟨h₁',h₂'⟩ := max_le_iff.mp hu'
    generalize H p.1 p.2 = s at *
    generalize H q.1 q.2 = t at *
    simp only [H, max_def]
    split_ifs <;> linarith
  unfold cost
  dsimp only
  unfold H at h
  linarith only [mul_le_mul_of_nonneg_left h hR.le]

private def objective (R : ℝ) (P Q : Law) (t : Plan) := total (box P Q) t.2 (cost R P Q t.1)

private lemma phi_eq {P Q : Law} {π : Pt →₀ ℝ} (hπ : IsCoupling P Q π) (R : ℝ) :
    couplingPhi R P Q π = objective R P Q (cap π.support,π) := by
  unfold couplingPhi
  rw [Finsupp.sum_of_support_subset _ (in_box hπ) _ (by simp)]
  rfl

private lemma optimum {P Q : Law} (hP : IsFinDist P) (hQ : IsFinDist Q) (R : ℝ) (hR : 0 < R) :
    ∃ t, good P Q t ∧ (∀ u, good P Q u → objective R P Q t ≤ objective R P Q u) ∧
      ∀ p q : Pt, 0 < t.2 p → 0 < t.2 q → p.1 < q.1 → q.2 ≤ p.2 := by
  let f := objective R P Q
  let z := fun p : Pt => p.1 * p.2
  let g := fun t : Plan => total (box P Q) t.2 z
  have hf : Continuous f := by unfold f objective total cost; fun_prop
  have hg : Continuous g := by unfold g total; fun_prop
  obtain ⟨v,hv,hmin⟩ := (compact_good P Q).exists_isMinOn ⟨_,product_good hP hQ⟩ hf.continuousOn
  have hc := (compact_good P Q).inter_right (isClosed_le hf (continuous_const (y := f v)))
  obtain ⟨t, ⟨ht,htv⟩, hbest⟩ := hc.exists_isMinOn ⟨v,hv,le_refl (f v)⟩ hg.continuousOn
  change f t ≤ f v at htv
  refine ⟨t,ht,fun u hu => htv.trans (hmin hu),?_⟩
  intro p q hp hq hx
  by_contra! hy
  obtain ⟨m, hm, d, hd, eq⟩ := swap_plan P Q t ht p q hp hq hx hy
  have he : f (t.1,m) ≤ f t := by
    change total _ m (cost R P Q t.1) ≤ total _ t.2 (cost R P Q t.1)
    rw [eq]
    have h := crossed_cost R hR P Q t.1 p q hx hy
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hd.le (by linarith only [h]))
  have h : total (box P Q) t.2 z ≤ total (box P Q) m z :=
    hbest (show (t.1,m) ∈ {u | good P Q u} ∩ {u | f u ≤ f v} from ⟨hm, he.trans htv⟩)
  rw [eq] at h
  unfold z at h
  dsimp only at h
  linarith only [h, mul_pos hd (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy))]

end

theorem solution (P Q : ℝ →₀ ℝ) (hP : IsFinDist P) (hQ : IsFinDist Q) (R : ℝ) (hR : 0 < R) :
    ∃ π : (ℝ × ℝ) →₀ ℝ, IsCoupling P Q π ∧ IsCounterMonotone π ∧
      ∀ π' : (ℝ × ℝ) →₀ ℝ, IsCoupling P Q π' → couplingPhi R P Q π ≤ couplingPhi R P Q π' := by
  obtain ⟨t,ht,hmin,hmono⟩ := optimum hP hQ R hR
  obtain ⟨hb,_,hn,ho,hbnd,hr,hc⟩ := ht
  have hs (p : Pt) (hp : t.2 p ≠ 0) : p ∈ box P Q := Classical.byContradiction fun hh => hp (ho p hh)
  let π := Finsupp.onFinset (box P Q) t.2 hs
  have hsub : π.support ⊆ box P Q := fun p hp => hs p (Finsupp.mem_support_iff.mp hp)
  have hπ : IsCoupling P Q π := by
    refine ⟨hn,?_,?_⟩
    · intro x
      rw [Finsupp.sum_of_support_subset _ hsub _ (by simp)]
      simpa [π,total,row,mul_ite] using hr x
    · intro y
      rw [Finsupp.sum_of_support_subset _ hsub _ (by simp)]
      simpa [π,total,col,mul_ite] using hc y
  refine ⟨π,hπ,?_,?_⟩
  · intro p hp q hq
    exact hmono p q (lt_of_le_of_ne (hn p) (Finsupp.mem_support_iff.mp hp).symm)
      (lt_of_le_of_ne (hn q) (Finsupp.mem_support_iff.mp hq).symm)
  · intro π' hπ'
    rw [phi_eq hπ,phi_eq hπ']
    refine le_trans ?_ (hmin _ (to_good hπ'))
    have hu : cap π.support ≤ t.1 := cap_le hb fun p hp =>
      (hbnd p).resolve_left (Finsupp.mem_support_iff.mp hp)
    apply Finset.sum_le_sum
    intro p _
    apply mul_le_mul_of_nonneg_left _ (hn p)
    unfold cost
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (max_le_max le_rfl
      (by dsimp; linarith only [hu])) hR.le)
