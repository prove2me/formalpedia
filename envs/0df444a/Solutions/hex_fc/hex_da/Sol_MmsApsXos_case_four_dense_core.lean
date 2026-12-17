-- Prove2me | solution 1 for MmsApsXos.case_four_dense_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:19:33.334652+00:00
-- url     : https://prove2.me/submissions/3104369b-e874-4e24-80d2-9b68b5dabfee

import Definitions.hex_65.hex_33.Def_MmsApsXos_Bipartite
import Definitions.hex_e7.hex_83.Def_MmsApsXos_Processes
import Definitions.hex_36.hex_ab.Def_MmsApsXos_Algorithm2
noncomputable section
open MmsApsXos Real
private lemma tangent {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y) :
    (x - a * log x) - (y - a * log y) ≤ (1 - a / x) * (x - y) := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  have := mul_le_mul_of_nonneg_left h ha
  field_simp at this ⊢
  nlinarith

private def L (a e x : ℝ) := 3/(4*a)*(x-(e+a)*log x)
private def H (a e x : ℝ) := 1/(2*(1-3*a))*(x-(e+12*a-3)*log x)
private def dl (a e x : ℝ) := 3/(4*a)*(1-(e+a)/x)
private def dh (a e x : ℝ) := 1/(2*(1-3*a))*(1-(e+12*a-3)/x)
private def pot (a e b x : ℝ) := if x ≤ b then L a e x else L a e b + H a e x - H a e b
private lemma slope_cmp {a e x : ℝ} (ha : 3/11 ≤ a) (ha1 : a<1/3)
    (hx : 3*a+e ≤ x) (hx0 : 0<x) : dl a e x ≤ dh a e x := by
  have ha0 : 0<a := by linarith
  have hp : 0<1-3*a := by linarith
  unfold dl dh
  field_simp
  nlinarith [mul_nonneg (show 0≤11*a-3 by linarith) (sub_nonneg.mpr hx)]

private lemma pot_tan {a e b x y : ℝ} (ha : 3/11 ≤ a) (ha1 : a<1/3) (he : 0≤e)
    (hb : 3*a+e ≤ b) (hy : 0<y) (hyx : y ≤ x) :
    pot a e b x - pot a e b y ≤
      (if 3*a ≤ x-e then dh a e x else dl a e x)*(x-y) := by
  have ha0 : 0<a := by linarith
  have hp : 0<1-3*a := by linarith
  have hx := hy.trans_le hyx
  have hlt {z w : ℝ} (hz : 0<z) (hw : 0<w) : L a e z - L a e w ≤ dl a e z*(z-w) := by
    unfold L dl
    nlinarith [mul_le_mul_of_nonneg_left (tangent (show 0 ≤ e+a by linarith) hz hw)
      (by positivity : 0 ≤ 3/(4*a))]
  have hht {z w : ℝ} (hz : 0<z) (hw : 0<w) : H a e z - H a e w ≤ dh a e z*(z-w) := by
    unfold H dh
    nlinarith [mul_le_mul_of_nonneg_left (tangent (show 0 ≤ e+12*a-3 by linarith) hz hw)
      (by positivity : 0 ≤ 1/(2*(1-3*a)))]
  by_cases hxb : x ≤ b
  · simp only [pot,if_pos hxb,if_pos (hyx.trans hxb)]
    split
    next h => exact (hlt hx hy).trans (mul_le_mul_of_nonneg_right (slope_cmp ha ha1 (by linarith) hx) (sub_nonneg.mpr hyx))
    next => exact hlt hx hy
  · have hh : 3*a ≤ x-e := by linarith
    simp only [pot,if_neg hxb,if_pos hh]
    split
    next hyb =>
      have hb0 : 0<b := by linarith
      have hmono : dh a e b ≤ dh a e x := by
        apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 1/(2*(1-3*a)))
        have := div_le_div_of_nonneg_left (show 0≤e+12*a-3 by linarith) hb0 (le_of_not_ge hxb)
        linarith
      have := mul_le_mul_of_nonneg_right ((slope_cmp ha ha1 hb hb0).trans hmono) (sub_nonneg.mpr hyb)
      linarith [hlt hb0 hy,hht hx hb0]
    next => linarith [hht hx hy]

private lemma fbar {a e b r β : ℝ} {n k : ℕ} (ha : 3/11 ≤ a) (ha1 : a<1/3)
    (he : 0≤e) (hr : a+e < r) (hrβ : r≤β) (hb : 3*a+e ≤ b) (hn : 0<n)
    (ht : (k:ℝ)/n ≤ pot a e b β - pot a e b r) : r ≤ gammaF a n β e k := by
  have ha0 : 0<a := by linarith
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hr0 : 0<r := by linarith
  have hp : 0<1-3*a := by linarith
  have hi (j : ℕ) (hj : j+1 ≤ k) :
      r ≤ gammaF a n β e (j+1) ∧
      pot a e b β - pot a e b (gammaF a n β e (j+1)) ≤ (j:ℝ)/n := by
    induction j with
    | zero => simpa [gammaF] using hrβ
    | succ j ih =>
      obtain ⟨hx,hL⟩ := ih (by omega)
      let x := gammaF a n β e (j+1)
      let y := gammaF a n β e (j+2)
      let g := if 3*a ≤ x-e then dh a e x else dl a e x
      have hx0 : 0<x := hr0.trans_le hx
      have hlow : 0<x-e-a := by dsimp only [x]; linarith
      have hstep : g*(x-y)=1/(n:ℝ) := by
        dsimp only [g,y,gammaF]
        change (if 3*a ≤ x-e then _ else _)*(x-(if 3*a ≤ x-e then (1-2*(1-3*a)/((x-e-12*a+3)*n))*x else (1-4*a/(3*(x-e-a)*n))*x)) = _
        split
        next h =>
          have hne : x-e-12*a+3 ≠ 0 := by linarith
          change (1/(2*(1-3*a))*(1-(e+12*a-3)/x))*
            (x-(1-2*(1-3*a)/((x-e-12*a+3)*n))*x) = _
          rw [show 1-(e+12*a-3)/x = (x-e-12*a+3)/x by field_simp; ring]
          generalize hz : x-e-12*a+3 = z at hne ⊢
          field_simp
          ring
        next h =>
          dsimp [dl]
          field_simp
          ring
      have hg : 0<g := by
        dsimp only [g]
        split
        next h =>
          have hhi : (e+12*a-3)/x < 1 := (div_lt_one hx0).mpr (by linarith)
          exact mul_pos (by positivity) (sub_pos.mpr hhi)
        next =>
          exact mul_pos (by positivity) (sub_pos.mpr ((div_lt_one hx0).mpr (by linarith)))
      have hyx : y ≤ x := by
        by_contra! hh
        nlinarith [mul_neg_of_pos_of_neg hg (sub_neg.mpr hh),one_div_pos.mpr hn']
      have hyr : r ≤ y := by
        by_contra! hh
        have htan := pot_tan ha ha1 he hb hr0 hx
        change pot a e b x - pot a e b r ≤ g*(x-r) at htan
        have hlt := mul_lt_mul_of_pos_left (show x-r < x-y by linarith) hg
        have hj' : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
        have ht' := (div_le_div_of_nonneg_right hj' hn'.le).trans ht
        rw [add_div] at ht'
        change pot a e b β - pot a e b x ≤ _ at hL
        linarith
      have htan := pot_tan ha ha1 he hb (hr0.trans_le hyr) hyx
      change pot a e b x - pot a e b y ≤ g*(x-y) at htan
      change pot a e b β - pot a e b x ≤ _ at hL
      refine ⟨hyr,?_⟩
      change pot a e b β - pot a e b y ≤ ((j+1:ℕ):ℝ)/n
      rw [Nat.cast_add_one,add_div]
      linarith
  cases k with
  | zero => exact hrβ
  | succ k => exact (hi k le_rfl).1

private lemma budget {q a t : ℝ} (hq :
    2*(12*q-3)*log (3*q) = (1-3*q)*(3*log 3-4))
    (hq1 : q<1/3) (ha : 3/11 ≤ a) (hat : a<t) (htq : t<q) :
    1 < L a 0 (3*q) + H a 0 1 - H a 0 (3*q) - L a 0 t := by
  have ha0 : 0<a := by linarith
  have ht0 : 0<t := by linarith
  have hq0 : 0<q := by linarith
  have hpa : 0<1-3*a := by linarith
  have hpq : 0<1-3*q := by linarith
  have hc : L q 0 (3*q) + H q 0 1 - H q 0 (3*q) - L q 0 q = 1 := by
    unfold L H
    simp only [zero_add,log_one,mul_zero,sub_zero]
    rw [log_mul (by norm_num : (3:ℝ)≠0) hq0.ne'] at hq ⊢
    field_simp
    nlinarith [congrArg (fun r : ℝ => q*r) hq]
  have hlo : L q 0 (3*q)-L q 0 q ≤ L a 0 (3*q)-L a 0 q := by
    unfold L
    simp only [zero_add]
    field_simp
    nlinarith [mul_nonneg hq0.le (show 0≤q-a by linarith)]
  have hhi : H q 0 1-H q 0 (3*q) ≤ H a 0 1-H a 0 (3*q) := by
    have hl := log_le_sub_one_of_pos (show 0<3*q by positivity)
    unfold H
    simp only [zero_add,log_one,mul_zero,sub_zero]
    field_simp
    nlinarith [mul_nonneg (show 0≤q-a by linarith) (show 0 ≤ 3*q-1-log (3*q) by linarith)]
  have hstrict : L a 0 t < L a 0 q := by
    apply mul_lt_mul_of_pos_left _ (by positivity : 0<3/(4*a))
    have htan := tangent ha0.le ht0 hq0
    have hd' : 0 < 1-a/t := sub_pos.mpr ((div_lt_one ht0).mpr hat)
    simp only [zero_add]
    nlinarith [mul_neg_of_pos_of_neg hd' (sub_neg.mpr htq)]
  linarith


open Finset
open scoped Topology
open Set in
private lemma crit : ∃ q : ℝ, 69/250<q ∧ q<1/3 ∧
    2*(12*q-3)*log (3*q) = (1-3*q)*(3*log 3-4) := by
  let f (x : ℝ) := 2*(12*x-3)*log (3*x) - (1-3*x)*(3*log 3-4)
  have hc : ContinuousOn f (Icc (69/250) (7/25)) := by
    intro x hx
    have hx' : 69/250 ≤ x := hx.1
    have hp : 3*x ≠ 0 := by linarith
    dsimp [f]
    fun_prop (disch := assumption)
  have hlo : 0 < f (69/250) := by
    have hh := abs_log_sub_add_sum_range_le (x:=43/250) (by norm_num) 5
    norm_num [sum_range_succ] at hh
    dsimp [f]
    norm_num
    linarith [(abs_le.mp hh).1, log_three_lt_d9]
  have hhi : f (7/25) ≤ 0 := by
    have hh := abs_log_sub_add_sum_range_le (x:=4/25) (by norm_num) 5
    norm_num [sum_range_succ] at hh
    dsimp [f]
    norm_num
    linarith [(abs_le.mp hh).2, log_three_gt_d9]
  obtain ⟨q,hq,hfq⟩ := intermediate_value_Icc' (by norm_num : (69/250:ℝ) ≤ 7/25) hc ⟨hhi,hlo.le⟩
  exact ⟨q,lt_of_le_of_ne hq.1 (fun h => by subst q; linarith),by linarith [hq.2],sub_eq_zero.mp hfq⟩

private lemma three_parts {m : ℕ} (T : Finset (Fin m)) (w : Fin m → ℝ) (a : ℝ)
    (hw : ∀ e, 0≤w e) (ha : 0<a) (hsmall : ∀ e ∈ T, w e<a) (hbig : 2*a ≤ ∑ e ∈ T,w e) :
    ∃ P Q R : Finset (Fin m), Disjoint P Q ∧ Disjoint P R ∧ Disjoint Q R ∧
      P ∪ Q ∪ R = T ∧ ∀ X ∈ [P,Q,R], (∑ e ∈ X,w e) ≤ (∑ e ∈ T,w e)/2 := by
  classical
  let h := (∑ e ∈ T,w e)/2
  let F := T.powerset.filter (fun X => (∑ e ∈ X,w e) ≤ h)
  have hF : ∅ ∈ F := by simp [F,h]; linarith
  obtain ⟨P,hP,hmax⟩ := exists_max_image F card ⟨∅,hF⟩
  obtain ⟨hp,hval⟩ := mem_filter.mp hP
  have hPT := mem_powerset.mp hp
  have hne : T \ P ≠ ∅ := by
    intro he
    have := sdiff_eq_empty_iff_subset.mp he
    have hh := le_antisymm hPT this
    subst T
    dsimp [h] at hval
    linarith
  obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr hne
  have heT := (mem_sdiff.mp he).1
  have heP := (mem_sdiff.mp he).2
  have hlarge : h < ∑ j ∈ insert e P,w j := by
    by_contra! hc
    have hi : insert e P ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset heT hPT),hc⟩
    simpa [heP] using hmax _ hi
  let Q := ({e} : Finset (Fin m))
  let R := T \ insert e P
  have hdis : Disjoint (insert e P) R := by rw [Finset.disjoint_left]; simp [R]; tauto
  have hcov : insert e P ∪ R = T := union_sdiff_of_subset (insert_subset heT hPT)
  have hsum := sum_union (f:=w) hdis
  rw [hcov] at hsum
  have hQR : P ∪ Q = insert e P := by ext; simp [Q]
  refine ⟨P,Q,R,by simp [Q,heP],hdis.mono_left (subset_insert _ _),
    hdis.mono_left (by simp [Q]),by rw [hQR,hcov],?_⟩
  intro X hX
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hX
  rcases hX with rfl|rfl|rfl
  · exact hval
  · simp [Q]; linarith [hsmall e heT]
  · dsimp [h] at hlarge
    linarith

private lemma split_ready {m : ℕ} (S T : Finset (Fin m)) (v : Finset (Fin m) → ℝ)
    (a : ℝ) (ha : 0<a) (hs : ∀ e∈T, v {e}<a) (hTS : T ⊆ S) (w : Fin m → ℝ)
    (hw : ∀ e,0≤w e) (hval : ∀ U, U ⊆ S → v U = ∑ e ∈ U,w e) :
    ∃ Bs, IsA3Split v a T Bs := by
  classical
  by_cases h2 : 2*a ≤ v T
  · obtain ⟨P,Q,R,hPQ,hPR,hQR,hcov,hpart⟩ := three_parts T w a hw ha (fun e he => by
      have hh := hval {e} (singleton_subset_iff.mpr (hTS he))
      simpa [hh] using hs e he) (by simpa [hval T hTS] using h2)
    have hPT : P⊆T := hcov ▸ (subset_union_left.trans subset_union_left)
    have hQT : Q⊆T := hcov ▸ (subset_union_right.trans subset_union_left)
    have hRT : R⊆T := hcov ▸ subset_union_right
    have hd (X : Finset (Fin m)) (hX : X⊆T) (hm : X ∈ [P,Q,R]) : a ≤ v (T\X) := by
      have hh := sum_sdiff (f:=w) hX
      rw [hval _ (sdiff_subset.trans hTS)]
      rw [hval _ hTS] at h2
      linarith [hpart X hm]
    by_cases h3 : 3*a ≤ v T
    · have hsum : v T = v P + v Q + v R := by
        rw [hval _ hTS,hval _ (hPT.trans hTS),hval _ (hQT.trans hTS),hval _ (hRT.trans hTS),← hcov,
          sum_union (Finset.disjoint_union_left.mpr ⟨hPR,hQR⟩),sum_union hPQ]
      obtain ⟨X,hX,hXT,hv⟩ : ∃ X ∈ [P,Q,R], X ⊆ T ∧ a ≤ v X := by
        by_cases hp : a≤v P
        · exact ⟨P,by simp,hPT,hp⟩
        by_cases hq : a≤v Q
        · exact ⟨Q,by simp,hQT,hq⟩
        exact ⟨R,by simp,hRT,by linarith⟩
      refine ⟨[X,T\X],fun _ h => by linarith,fun _ => ⟨rfl,?_,?_⟩⟩
      · intro B hB
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
        rcases hB with rfl|rfl
        · exact ⟨hXT,hv⟩
        · exact ⟨sdiff_subset,hd _ hXT hX⟩
      · simp [Finset.disjoint_left]; tauto
    · refine ⟨[T\P,T\Q,T\R],fun _ _ => ⟨rfl,?_,?_⟩,fun h => (h3 h).elim⟩
      · intro B hB
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
        rcases hB with rfl|rfl|rfl
        · exact ⟨sdiff_subset,hd _ hPT (by simp)⟩
        · exact ⟨sdiff_subset,hd _ hQT (by simp)⟩
        · exact ⟨sdiff_subset,hd _ hRT (by simp)⟩
      · intro e
        have hmem : e∈T ↔ e∈P ∨ e∈Q ∨ e∈R := by rw [← hcov]; simp [or_assoc]
        by_cases h : e∈T <;> by_cases hp : e∈P <;> by_cases hq : e∈Q <;>
          by_cases hr : e∈R <;> simp_all
  · exact ⟨[],fun h _ => (h2 h).elim,fun h => (h2 (by linarith)).elim⟩

private noncomputable def valAt {m : ℕ} (p : Fin m → ℝ) (B : Finset (Fin m)) (e : Fin m) :=
  if e ∈ B then p e else 0
private noncomputable def price {m : ℕ} (p : Fin m → ℝ) (B : Finset (Fin m)) := ∑ e, valAt p B e
private noncomputable def countWeight (a x : ℝ) : ℝ :=
  if x < a then 0 else if x < 2*a then 1 else if x < 3*a then 3/2 else 2

private lemma pack_two {m : ℕ} {p : Fin m → ℝ} (hp : ∀ e, 0≤p e) {B C T : Finset (Fin m)}
    (hB : B⊆T) (hC : C⊆T) (hd : Disjoint B C) : price p B + price p C ≤ price p T := by
  unfold price
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have h : e∈B → e∉C := fun he => Finset.disjoint_left.mp hd he
  by_cases hb : e ∈ B <;> by_cases hc : e ∈ C <;> by_cases ht : e ∈ T <;>
    simp_all [valAt] <;> grind

private lemma pack_three {m : ℕ} {p : Fin m → ℝ} (hp : ∀ e, 0≤p e) {B C D T : Finset (Fin m)}
    (hB : B⊆T) (hC : C⊆T) (hD : D⊆T)
    (hd : ∀ e, ([B,C,D].filter (fun X => decide (e∈X))).length ≤ 2) :
    price p B + price p C + price p D ≤ 2*price p T := by
  unfold price
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro e _
  specialize hd e
  by_cases hb : e ∈ B <;> by_cases hc : e ∈ C <;> by_cases hh : e ∈ D <;> by_cases ht : e ∈ T <;>
    simp_all [valAt] <;> first | linarith [hp e] | grind

private lemma local_cost {m : ℕ} {p : Fin m → ℝ} (hp : ∀ e,0≤p e) {S T : Finset (Fin m)}
    {v : Finset (Fin m) → ℝ} {a d : ℝ} (ha : 0<a) (hTS : T ⊆ S) (Bs : List (Finset (Fin m)))
    (hsp : IsA3Split v a T Bs)
    (hmid : a ≤ v T → v T < 2*a → d ≤ price p T)
    (hhi : 2*a ≤ v T → ∀ B ∈ Bs, a ≤ v B → d ≤ price p B) :
    countWeight a (v T) * d ≤ price p T := by
  unfold countWeight
  split
  next => simp only [zero_mul]; exact sum_nonneg fun e _ => by unfold valAt; split <;> first | exact hp e | exact le_rfl
  next h1 =>
    split
    next h2 => simpa using hmid (le_of_not_gt h1) h2
    next h2 =>
      have h2' := le_of_not_gt h2
      split
      next h3 =>
        obtain ⟨hn,hm,hd⟩ := hsp.1 h2' h3
        match Bs with
        | [B,C,D] =>
          have hb := hm B (by simp)
          have hc := hm C (by simp)
          have hh := hm D (by simp)
          linarith [pack_three hp hb.1 hc.1 hh.1 hd, hhi h2' B (by simp) hb.2,
            hhi h2' C (by simp) hc.2,hhi h2' D (by simp) hh.2]
        | [] | [_] | [_,_] | _::_::_::_::_ => simp at hn
      next h3 =>
        obtain ⟨hn,hm,hd⟩ := hsp.2 (le_of_not_gt h3)
        match Bs with
        | [B,C] =>
          have hb := hm B (by simp)
          have hc := hm C (by simp)
          have hdis : Disjoint B C := (List.pairwise_cons.mp hd).1 C (by simp)
          linarith [pack_two hp hb.1 hc.1 hdis,hhi h2' B (by simp) hb.2,hhi h2' C (by simp) hc.2]
        | [] | [_] | _::_::_::_ => simp at hn

private lemma packing {m : ℕ} (p : Fin m → ℝ) (hp : ∀ e,0≤p e) (lam : Finset (Fin m) → ℝ)
    (r : ℝ) (hl : ∀ e, ∑ S ∈ univ.filter (fun S : Finset (Fin m) => e ∈ S), lam S ≤ r) :
    ∑ S, lam S * price p S ≤ r * price p univ := by
  unfold price valAt
  simp only [mem_univ,if_true,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  have hh := mul_le_mul_of_nonneg_right (hl e) (hp e)
  simpa [sum_mul,sum_filter] using hh

private lemma affine (a x : ℝ) (ha : 0<a) (ha' : a≤1/3) (hx : x≤1) :
    (a≤3/11 → 2*(x-a) ≤ (1-a)*countWeight a x) ∧
    (3/11≤a → x-12*a+3 ≤ 2*(1-3*a)*countWeight a x) ∧
    (3/11≤a → 3*(x-a) ≤ 4*a*countWeight a x) := by
  unfold countWeight
  split_ifs <;> refine ⟨fun _ => ?_, fun _ => ?_,fun _ => ?_⟩ <;> linarith

private lemma weighted_affine {ι : Type*} [Fintype ι] (w x y : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i,w i = 1) (A B C : ℝ) (h : ∀ i, 0 < w i → A*x i+B ≤ C*y i) :
    A*(∑ i,w i*x i)+B ≤ C*(∑ i,w i*y i) := by
  have lh : ∑ i,w i*(A*x i+B) = A*(∑ i,w i*x i) + B := by
    simp only [mul_add,sum_add_distrib]
    rw [← sum_mul,hw1,one_mul,mul_sum]
    congr 1; apply sum_congr rfl; intros; ring
  have rh : ∑ i,w i*(C*y i) = C*(∑ i,w i*y i) := by
    rw [mul_sum]; apply sum_congr rfl; intros; ring
  rw [← lh,← rh]
  apply sum_le_sum
  intro i _
  rcases (hw i).eq_or_lt with he|hp
  · simp [← he]
  · exact mul_le_mul_of_nonneg_left (h i hp) hp.le

private lemma convert_loss {d Z b n A L : ℝ} (hd : 0≤d) (hn : 0<n) (hA : 0<A)
    (hL : 0<L) (h : Z*d ≤ 1/n*b) (hl : L ≤ A*Z) :
    (1-A/(L*n))*b ≤ b-d := by
  have hh := mul_le_mul_of_nonneg_right hl hd
  have h' := mul_le_mul_of_nonneg_left h hA.le
  have h'' : L*d ≤ A*(1/n*b) := by linarith only [hh,h', show (A*Z)*d = A*(Z*d) by ring]
  have hs := mul_le_mul_of_nonneg_right h'' hn.le
  have he : A*(1/n*b)*n = A*b := by field_simp
  rw [he] at hs
  have hbound : d ≤ A*b/(L*n) := (le_div_iff₀ (mul_pos hL hn)).mpr (by nlinarith)
  convert (sub_le_sub_left hbound b) using 1 <;> ring


private abbrev target : ℝ := 69/250

private structure Cert {m : ℕ} (n : ℕ) (M : Finset (Fin m)) (v : Finset (Fin m) → ℝ) (z : ℝ) where
  w : Finset (Fin m) → ℝ
  W : Finset (Fin m) → Fin m → ℝ
  pos : ∀ S,0≤w S
  total : ∑ S,w S = 1
  inside : ∀ S,0<w S → S⊆M
  load : ∀ e, ∑ S ∈ univ.filter (fun S : Finset (Fin m) => e∈S),w S ≤ 1/(n:ℝ)
  wpos : ∀ S e,0≤W S e
  unit : ∀ S,0<w S → ∑ e ∈ S,W S e=1
  minor : ∀ S,0<w S → ∀ B⊆S, z*(∑ e ∈ B,W S e) ≤ v B


open AnyPriceShare.Bidding
private abbrev a : ℝ := 2751/10000
private lemma xmono {m : ℕ} {v : Finset (Fin m) → ℝ} (h : DSICHardRev.IsXOS v) :
    Monotone v ∧ v ∅=0 := by
  obtain ⟨W,hW,hp,hv⟩ := h
  refine ⟨?_,by simp [hv]⟩
  intro S T h
  rw [hv,hv]
  exact sup'_le _ _ fun w hw => (sum_le_sum_of_subset_of_nonneg h fun j _ _ => hp w hw j).trans (le_sup' _ hw)

private lemma attain {m n : ℕ} (v : Finset (Fin m) → ℝ) :
    ∃ w : Finset (Fin m) → ℝ, (∑ S,w S=1) ∧ (∀ S,0≤w S) ∧
      (∀ S,0<w S → anyPriceDual (1/(n:ℝ)) v univ ≤ v S) ∧
      ∀ e, (∑ S ∈ univ.filter (fun S : Finset (Fin m) => e∈S), w S) ≤ 1/(n:ℝ) := by
  classical
  let F (b : ℝ) := ∃ w : Finset (Fin m) → ℝ, (∑ S,w S=1) ∧ (∀ S,0≤w S) ∧
    (∀ S,v S<b → w S=0) ∧ ∀ e,(∑ S ∈ univ.filter (fun S : Finset (Fin m) => e∈S),w S) ≤ 1/(n:ℝ)
  let A := (univ.image v).filter F
  have em : F (v ∅) := by
    refine ⟨fun S => if S=∅ then 1 else 0,by simp,?_,?_,?_⟩
    · intro S; by_cases hh : S=∅ <;> simp [hh]
    · intro S h; by_cases hh : S=∅ <;> simp_all
    · intro e; simp
  have live : A.Nonempty := ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),em⟩⟩
  have best := (mem_filter.mp (max'_mem A live)).2
  have hsup : anyPriceDual (1/(n:ℝ)) v univ ≤ A.max' live := by
    unfold anyPriceDual
    simp only [powerset_univ,mem_univ,true_implies]
    apply csSup_le (s:={b | F b}) ⟨_,em⟩
    rintro b ⟨w,hw,hp,hb,hl⟩
    let S := univ.filter (fun T => 0<w T)
    have hS : S.Nonempty := by
      by_contra! h
      have zero : ∀ T, w T=0 := fun T => le_antisymm (le_of_not_gt (fun hT => by
        have : T ∈ S := mem_filter.mpr ⟨mem_univ _,hT⟩
        simpa [h] using this)) (hp T)
      simp [zero] at hw
    obtain ⟨T,hT,hmin⟩ := exists_min_image S v hS
    have hfar : F (v T) := by
      refine ⟨w,hw,hp,fun B hB => ?_,hl⟩
      exact le_antisymm (le_of_not_gt (fun h => (not_lt_of_ge (hmin _ (mem_filter.mpr ⟨mem_univ _,h⟩))) hB)) (hp _)
    have bb : b ≤ v T := le_of_not_gt (fun h => (ne_of_gt (mem_filter.mp hT).2) (hb _ h))
    exact bb.trans (le_max' _ _ (mem_filter.mpr ⟨mem_image_of_mem v (mem_univ T),hfar⟩))
  obtain ⟨w,hw,hp,hb,hl⟩ := best
  exact ⟨w,hw,hp,fun S hs => hsup.trans (le_of_not_gt (fun h => hs.ne' (hb _ h))),hl⟩

private lemma supporting {m : ℕ} {v : Finset (Fin m) → ℝ} (hv : DSICHardRev.IsXOS v)
    (A : Finset (Fin m)) : ∃ w : Fin m → ℝ, (∀ e, 0≤w e) ∧ (∑ e ∈ A,w e)=v A ∧
      ∀ B, (∑ e ∈ B,w e) ≤ v B := by
  obtain ⟨W,hW,hp,he⟩ := hv
  obtain ⟨w,hw,h⟩ := exists_mem_eq_sup' hW (fun w => ∑ e ∈ A,w e)
  exact ⟨w,hp _ hw,(he A ▸ h.symm),fun B => (le_sup' (fun w => ∑ e ∈ B,w e) hw).trans_eq (he B).symm⟩

private def cap {m : ℕ} (v : Finset (Fin m) → ℝ) (t : ℝ) (B : Finset (Fin m)) :=
  if 0<t then min 1 (v B/t) else 1

private lemma cap_price {m : ℕ} {v : Finset (Fin m) → ℝ} (hv : DSICHardRev.IsXOS v)
    (t : ℝ) (A : Finset (Fin m)) : ∃ p : Fin m → ℝ, (∀ e,0≤p e) ∧
      (∑ e,p e) ≤ 1 ∧ ∀ B, cap v t A - cap v t (A \ B) ≤ ∑ e ∈ B,p e := by
  classical
  obtain ⟨w,hp,hval,hminor⟩ := supporting hv A
  by_cases ht : 0<t
  · let s := max t (v A)
    have hs : 0<s := ht.trans_le (le_max_left _ _)
    let p (e : Fin m) := if e∈A then w e/s else 0
    have repr (B : Finset (Fin m)) : (∑ e ∈ B,p e) = (∑ e ∈ B∩A,w e)/s := by
      dsimp [p]; rw [sum_div,← sum_filter]; congr 1
    have valpos (B : Finset (Fin m)) : 0≤v B := by
      have h := (xmono hv).1 (empty_subset B); rwa [(xmono hv).2] at h
    have heq : cap v t A = v A/s := by
      dsimp [cap,s]
      rw [if_pos ht]
      rcases le_total t (v A) with h|h
      · rw [max_eq_right h,min_eq_left ((le_div_iff₀ ht).mpr (by simpa using h)),div_self (ht.trans_le h).ne']
      · rw [max_eq_left h,min_eq_right ((div_le_one ht).mpr h)]
    refine ⟨p,fun e => by dsimp [p]; split <;> first | exact div_nonneg (hp _) hs.le | rfl,?_,?_⟩
    · rw [repr,univ_inter,hval]; exact (div_le_one hs).mpr (le_max_right _ _)
    · intro B
      have hb : (∑ e ∈ A \ B,w e)/s ≤ cap v t (A \ B) := by
        rw [cap,if_pos ht]; apply le_min
        · apply (div_le_one hs).mpr
          exact (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun e _ _ => hp e)).trans (hval ▸ le_max_right _ _)
        · exact (div_le_div_of_nonneg_right (hminor _) hs.le).trans
            (div_le_div_of_nonneg_left (valpos _) ht (le_max_left _ _))
      rw [heq,repr]
      have he : (∑ e ∈ A \ B,w e)+(∑ e ∈ B ∩ A,w e)=v A := by
        rw [inter_comm B A,← hval]
        rw [add_comm]; exact sum_inter_add_sum_sdiff ..
      have eq : (∑ e ∈ A \ B,w e)/s+(∑ e ∈ B ∩ A,w e)/s=v A/s := by rw [← add_div,he]
      linarith
  · exact ⟨fun _ => 0,fun _ => le_rfl,by simp,by simp [cap,ht]⟩

private lemma welfare {n m : ℕ} (U : Finset (Fin n)) (W : Finset (Fin m))
    (v : Fin n → Finset (Fin m) → ℝ) (hv : ∀ i, DSICHardRev.IsXOS (v i))
    (t : Fin n → ℝ) (base : Fin m → ℝ) (hb : ∀ e,0≤base e)
    (chooseB : ∀ i ∈ U, 0<t i → ∀ p : Fin m → ℝ, (∀ e,0≤p e) →
      (∑ e,p e) ≤ U.card + ∑ e,base e →
      ∃ B ⊆ W, t i ≤ v i B ∧ (∑ e ∈ B,p e) ≤ 1/2) :
    ∃ Q : Fin n → Finset (Fin m), (∀ i ∈ U, Q i ⊆ W) ∧
      (∀ i ∈ U, ∀ j ∈ U, i≠j → Disjoint (Q i) (Q j)) ∧
      (∀ i ∈ U,t i/2 ≤ v i (Q i)) ∧
      (∑ i ∈ U,∑ e ∈ Q i,base e) ≤ U.card := by
  classical
  let good (Q : Fin n → Finset (Fin m)) := (∀ i∈U,Q i⊆W) ∧ ∀ i∈U,∀ j∈U,i≠j → Disjoint (Q i) (Q j)
  let gain (Q : Fin n → Finset (Fin m)) (i : Fin n) := cap (v i) (t i) (Q i) - ∑ e ∈ Q i,base e
  let score (Q : Fin n → Finset (Fin m)) := ∑ i ∈ U,gain Q i
  let emptyQ : Fin n → Finset (Fin m) := fun _ => ∅
  have he : good emptyQ := ⟨fun _ _ => empty_subset _,fun _ _ _ _ _ => by simp [emptyQ]⟩
  obtain ⟨Q,hQ,hmax⟩ := exists_max_image (univ.filter good) score ⟨_,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have hg := (mem_filter.mp hQ).2
  have bound (Q : Fin n → Finset (Fin m)) (i) : cap (v i) (t i) (Q i) ≤ 1 := by
    dsimp [cap]; split <;> first | exact min_le_left _ _ | rfl
  have nonneg : 0 ≤ score emptyQ := by
    apply sum_nonneg; intro i _
    dsimp [gain,emptyQ]; rw [sub_zero,cap,(xmono (hv i)).2]
    split <;> simp
  have damage : (∑ i ∈ U, ∑ e ∈ Q i,base e) ≤ U.card := by
    have hmax' := nonneg.trans (hmax _ (mem_filter.mpr ⟨mem_univ _,he⟩))
    dsimp [score,gain] at hmax'
    rw [sum_sub_distrib] at hmax'
    have hcap := sum_le_sum (s:=U) (fun i _ => bound Q i)
    simpa using (show (∑ i ∈ U, ∑ e ∈ Q i,base e) ≤ ∑ _i ∈ U,(1:ℝ) by linarith)
  refine ⟨Q,hg.1,hg.2,?_,damage⟩
  intro i hi
  have hval : 0 ≤ v i (Q i) := by have h := (xmono (hv i)).1 (empty_subset (Q i)); rwa [(xmono (hv i)).2] at h
  by_cases ht : 0<t i
  swap
  · linarith
  by_contra! small
  have low : cap (v i) (t i) (Q i)<1/2 := by
    rw [cap,if_pos ht]
    apply lt_of_le_of_lt (min_le_right _ _) ((div_lt_iff₀ ht).mpr (by linarith))
  choose charge cpos ctot clos using fun j => cap_price (hv j) (t j) (Q j)
  let p (e : Fin m) := base e + ∑ j ∈ U,charge j e
  have ppos e : 0 ≤ p e := add_nonneg (hb _) (sum_nonneg fun j _ => cpos j _)
  have boundP : (∑ e,p e) ≤ U.card+∑ e, base e := by
    dsimp [p]; rw [sum_add_distrib,sum_comm]
    have h := sum_le_sum (s:=U) (fun j _ => ctot j)
    simp at h
    linarith
  obtain ⟨B,hBW,hB,cost⟩ := chooseB i hi ht p ppos boundP
  let Q' (j : Fin n) := if j=i then B else Q j \ B
  have good' : good Q' := by
    refine ⟨fun j hj => ?_,?_⟩
    · by_cases h : j=i <;> simp only [Q',h,if_true,if_false]
      exact hBW
      exact sdiff_subset.trans (hg.1 j hj)
    · intro j hj k hk hjk
      by_cases hji : j=i <;> by_cases hki : k=i
      · exact (hjk (hji.trans hki.symm)).elim
      · simp only [Q',if_pos hji,if_neg hki]; exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
      · simp only [Q',if_neg hji,if_pos hki]; exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'
      · simp only [Q',if_neg hji,if_neg hki]; exact (hg.2 j hj k hk hjk).mono sdiff_subset sdiff_subset
  have big : cap (v i) (t i) B = 1 := by
    rw [cap,if_pos ht,min_eq_left ((le_div_iff₀ ht).mpr (by simpa using hB))]
  have other (j) (hj : j ∈ U.erase i) : gain Q j - gain Q' j ≤ ∑ e ∈ B, charge j e := by
    dsimp [gain,Q']; rw [if_neg (mem_erase.mp hj).1]
    have sub := sum_le_sum_of_subset_of_nonneg (show Q j \ B ⊆ Q j from sdiff_subset) (fun e _ _ => hb e)
    linarith [clos j B]
  have all := sum_le_sum (s:=U.erase i) other
  rw [sum_sub_distrib] at all
  have basepos := sum_nonneg (s:=Q i) (fun e _ => hb e)
  have inc : gain Q i - gain Q' i < (∑ e∈B,base e)-1/2 := by
    dsimp [gain,Q']; rw [if_pos rfl,big]; linarith
  have cost' : (∑ e ∈ B,base e)+(∑ j ∈ U.erase i,∑ e∈B,charge j e) ≤ 1/2 := by
    dsimp [p] at cost; rw [sum_add_distrib,sum_comm] at cost
    have le := sum_le_sum_of_subset_of_nonneg (erase_subset i U) (fun j _ _ => sum_nonneg (s:=B) (fun e _ => cpos j e))
    linarith
  have last := hmax _ (mem_filter.mpr ⟨mem_univ _,good'⟩)
  dsimp [score] at last
  rw [← sum_erase_add _ _ hi,← sum_erase_add _ _ hi] at last
  linarith

private lemma expected_price {m : ℕ} (p : Fin m → ℝ) (hp : ∀ e,0≤p e)
    (lam : Finset (Fin m) → ℝ) (r : ℝ)
    (hl : ∀ e, ∑ S ∈ univ.filter (fun S : Finset (Fin m) => e∈S),lam S ≤ r) :
    (∑ S,lam S*(∑ e ∈ S,p e)) ≤ r*∑ e,p e := by
  classical
  have rep (S : Finset (Fin m)) : (∑ e∈S,p e)=∑ e, if e∈S then p e else 0 := by
    rw [← sum_filter]; simp
  simp_rw [rep,mul_sum]
  rw [sum_comm]
  simp only [mem_univ,if_true]
  apply sum_le_sum
  intro e _
  simpa [sum_filter,sum_mul,mul_ite] using mul_le_mul_of_nonneg_right (hl e) (hp e)

private lemma finish_matching {n m : ℕ} (hn : 0<n) (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, Monotone (v i)) (z : Fin n → ℝ) (U : Finset (Fin n)) (W : Finset (Fin m))
    (M : Finset (Fin n × Fin m)) (hm : IsPerfectMatchingBetween (fun i e => z i ≤ v i {e}) U W M)
    (Q : Fin n → Finset (Fin m)) (inside : ∀ i ∉ U, Disjoint W (Q i))
    (sep : ∀ i ∉ U,∀ j ∉ U,i≠j → Disjoint (Q i) (Q j)) (val : ∀ i ∉ U,z i ≤ v i (Q i)) :
    ∃ P : Fin m → Fin n, ∀ i,z i ≤ v i (allocBundle P i) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let P (e : Fin m) : Fin n := if h : ∃ p ∈ M,p.2=e then h.choose.1 else
    if h : ∃ j ∉ U,e ∈ Q j then h.choose else 0
  refine ⟨P,fun i => ?_⟩
  by_cases hi : i ∈ U
  · obtain ⟨p,hp,rfl⟩ := hm.2.2.1 _ hi
    refine (hm.1.1 _ hp).trans (hv _ (singleton_subset_iff.mpr ?_))
    have wit : ∃ q∈M,q.2=p.2 := ⟨p,hp,rfl⟩
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    simpa only [P,dif_pos wit] using congrArg Prod.fst (hm.1.2.2 _ wit.choose_spec.1 _ hp wit.choose_spec.2)
  · apply (val i hi).trans (hv _ ?_)
    intro e he
    have no : ¬ ∃ q∈M,q.2=e := by
      rintro ⟨q,hq,rfl⟩
      exact disjoint_left.mp (inside i hi) (hm.2.1 q hq).2 he
    have wit : ∃ j ∉ U,e∈Q j := ⟨i,hi,he⟩
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [P,dif_neg no,dif_pos wit]
    by_contra hne
    exact disjoint_left.mp (sep _ wit.choose_spec.1 _ hi hne) wit.choose_spec.2 he


private lemma p_sum {m : ℕ} (p : Fin m → ℝ) (S : Finset (Fin m)) :
    price p S = ∑ e∈S,p e := by simp [price,valAt,← sum_filter]
private def mass {m : ℕ} (w : Finset (Fin m) → ℝ) (W : Finset (Fin m) → Fin m → ℝ)
    (F : Finset (Fin m) → Finset (Fin m)) := ∑ S,w S*(∑ e∈F S,W S e)
private def rate (g e : ℝ) (n : ℕ) := if 3*target ≤ g-e then
    2*(1-3*target)/((g-e-12*target+3)*n) else 4*target/(3*(g-e-target)*n)
private lemma gamma_step (n k : ℕ) (b e : ℝ) (hk : 1≤k) :
    gammaF target n b e (k+1) = (1-rate (gammaF target n b e k) e n)*gammaF target n b e k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  rw [gammaF,rate]
  split <;> simp_all
private lemma rate_pos {g e : ℝ} {n : ℕ} (hn : 0<n) (h : target < g-e) : 0 < rate g e n := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  dsimp [rate]
  split
  next hh => exact div_pos (by norm_num [target]) (mul_pos (by dsimp [target] at *; linarith) hn')
  next => exact div_pos (by norm_num [target]) (mul_pos (by linarith) hn')
private lemma perturbed :
    ∃ e : ℝ, 0<e ∧ e<1/100 ∧ ∀ n : ℕ,0<n → ∀ k≤n,
      target+e < gammaF target n (1-e) e k := by
  obtain ⟨q,htq,hq,heq⟩ := crit
  let r := (target+q)/2
  have hat : target<r := by dsimp [r,target] at *; linarith
  have hrq : r<q := by dsimp [r,target] at *; linarith
  have hbudget := budget heq hq (by norm_num [target] : 3/11 ≤ target) hat hrq
  let f (e : ℝ) := L target e (3*q) + H target e (1-e) - H target e (3*q) - L target e r
  have hf : ContinuousAt f 0 := by
    unfold f L H; fun_prop (disch := norm_num)
  have h0 : 1<f 0 := by simpa [f] using hbudget
  have near :=  (hf.eventually (lt_mem_nhds h0)).and
    ((gt_mem_nhds (show (0 : ℝ) < min (1/100) (min (r-target) (min (1-3*q) (3*q-3*target))) by
      simp only [lt_min_iff]; exact ⟨by norm_num,by linarith,by linarith,by linarith⟩)))
  obtain ⟨d,hd,ball⟩ := Metric.eventually_nhds_iff.mp near
  let e := d/2
  have he : 0<e := by dsimp [e]; linarith
  obtain ⟨hb,hs⟩ := ball (y:=e) (by rw [Real.dist_eq,sub_zero,abs_of_pos he]; dsimp [e]; linarith)
  simp only [lt_min_iff,Set.mem_Iio] at hs
  refine ⟨e,he,hs.1,fun n hn k hk => ?_⟩
  have ep : e < r-target := hs.2.1
  have ep' : e<1-3*q := hs.2.2.1
  have ep'' : e<3*q-3*target := hs.2.2.2
  apply lt_of_lt_of_le (show target+e<r by linarith)
  apply @fbar target e (3*q) r (1-e) n k (by norm_num [target]) (by norm_num [target])
    he.le (by linarith) (by dsimp [r,target] at *; linarith) (by linarith) hn
  have frac := (div_le_one (by exact_mod_cast hn : 0<(n:ℝ))).mpr (by exact_mod_cast hk : (k:ℝ)≤n)
  apply frac.trans
  simpa [pot,show ¬(1-e≤3*q) by linarith,show r≤3*q by dsimp [r,target] at *; linarith,f] using hb.le

private lemma offer {m n : ℕ} {M : Finset (Fin m)} {v : Finset (Fin m) → ℝ} {z : ℝ}
    (C : Cert n M v z) (hn : 0<n) (hz : 0<z) (F : Finset (Fin m) → Finset (Fin m))
    (hF : ∀ S,F S ⊆ S) (hsmall : ∀ S,0<C.w S → ∀ e∈F S,v {e} < target*z)
    (g δ : ℝ) (hg : target < g-δ) (hcur : g-δ ≤ mass C.w C.W F)
    (p : Fin m → ℝ) (hp : ∀ e,0≤p e) :
    ∃ S, 0<C.w S ∧ ∃ B⊆F S, target ≤ ∑ e∈B,C.W S e ∧
      price p B ≤ rate g δ n * price p univ := by
  classical
  let y := fun S => ∑ e ∈ F S,C.W S e
  let Z := ∑ S,C.w S*countWeight target (y S)
  have ha : 0<target := by norm_num [target]
  have hne : ∃ S, 0<C.w S ∧ target≤y S := by
    by_contra! h
    have hh : ∑ S,C.w S*y S ≤ ∑ S,C.w S*target := by
      apply sum_le_sum; intro S _
      rcases (C.pos S).eq_or_lt with h0|h'
      · simp [← h0]
      · exact mul_le_mul_of_nonneg_left (h S h').le h'.le
    rw [← sum_mul,C.total,one_mul] at hh
    exact hg.not_ge (hcur.trans hh)
  let A := univ.filter (fun B => ∃ S,0<C.w S ∧ B⊆F S ∧ target≤∑ e∈B,C.W S e)
  have hA : A.Nonempty := by
    obtain ⟨S,hs,ht⟩ := hne
    exact ⟨F S,mem_filter.mpr ⟨mem_univ _,S,hs,Subset.rfl,ht⟩⟩
  obtain ⟨B,hB,hmin⟩ := exists_min_image A (price p) hA
  obtain ⟨S,hs,sub,hv⟩ := (mem_filter.mp hB).2
  refine ⟨S,hs,B,sub,hv,?_⟩
  let d := price p B
  have hd : 0≤d := by dsimp [d]; rw [p_sum]; exact sum_nonneg (fun e _ => hp e)
  have hlocal (S) (hs : 0<C.w S) : countWeight target (y S)*d ≤ price p S := by
    let T := F S
    let u (X : Finset (Fin m)) := ∑ e∈X,C.W S e
    have hsm : ∀ e∈T,C.W S e<target := by
      intro e he
      have hh := C.minor S hs {e} (singleton_subset_iff.mpr (hF S he))
      simp at hh
      nlinarith [hsmall S hs e he]
    obtain ⟨Bs,hBs⟩ := split_ready T T u target ha (fun e he => by simpa [u] using hsm e he) le_rfl (C.W S) (C.wpos S)
      (fun _ _ => rfl)
    have cheap (X : Finset (Fin m)) (hX : X⊆T) (hv : target≤u X) : d≤price p X :=
      hmin X (mem_filter.mpr ⟨mem_univ _,S,hs,hX,hv⟩)
    apply (local_cost hp ha (hF S) Bs hBs (fun h _ => cheap _ le_rfl h) (fun h X hm hX => ?_)).trans
    · rw [p_sum,p_sum]; exact sum_le_sum_of_subset_of_nonneg (hF S) (fun e _ _ => hp e)
    · by_cases h3 : 3*target≤u T
      · exact cheap _ ((hBs.2 h3).2.1 X hm).1 hX
      · exact cheap _ ((hBs.1 h (lt_of_not_ge h3)).2.1 X hm).1 hX
  have hZ : Z*d ≤ 1/(n:ℝ)*price p univ := by
    apply le_trans _ (packing p hp C.w _ C.load)
    dsimp only [Z]; rw [sum_mul]; apply sum_le_sum; intro S _
    rcases (C.pos S).eq_or_lt with he|he
    · simp [← he]
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hlocal S he) he.le
  have hy (S) (hs : 0<C.w S) : y S ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (hF S) (fun e _ _ => C.wpos S e)).trans_eq (C.unit S hs)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have bound {A L : ℝ} (hA : 0<A) (hL : 0<L) (hle : L≤A*Z) :
      d ≤ A/(L*n)*price p univ := by
    have aux := mul_le_mul_of_nonneg_right hle hd
    have aux' := mul_le_mul_of_nonneg_left hZ hA.le
    rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos hL hn')]
    rw [one_div_mul_eq_div,← mul_div_assoc] at aux'
    have hp' := (le_div_iff₀ hn').mp aux'
    nlinarith [mul_le_mul_of_nonneg_right aux hn'.le]
  dsimp only [rate]
  split
  next h3 =>
    apply bound (by norm_num [target]) (by dsimp [target] at *; linarith)
    have h := weighted_affine C.w y (fun S => countWeight target (y S)) C.pos C.total
      1 (3-12*target) (2*(1-3*target)) (fun S hs => by linarith [(affine target _ ha (by norm_num [target]) (hy S hs)).2.1 (by norm_num [target])])
    change g-δ ≤ ∑ S,C.w S*y S at hcur
    change _ ≤ 2*(1-3*target)*Z at h
    linarith
  next =>
    apply bound (by norm_num [target]) (by linarith)
    have h := weighted_affine C.w y (fun S => countWeight target (y S)) C.pos C.total
      3 (-3*target) (4*target) (fun S hs => by linarith [(affine target _ ha (by norm_num [target]) (hy S hs)).2.2 (by norm_num [target])])
    change g-δ ≤ ∑ S,C.w S*y S at hcur
    change _ ≤ 4*target*Z at h
    linarith

private noncomputable def certificate {m n : ℕ} (v : Finset (Fin m) → ℝ) (hv : DSICHardRev.IsXOS v)
    (z : ℝ) (hz : 0<z) (h : z=anyPriceDual (1/(n:ℝ)) v univ) : Cert n univ v z := by
  classical
  let lam := (attain (n:=n) v).choose
  obtain ⟨hl,hp,hge,hload⟩ := (attain (n:=n) v).choose_spec
  let W := fun S => (supporting hv S).choose
  have hw S := (supporting hv S).choose_spec
  let ws := fun S e => if 0<v S then W S e/v S else 0
  have vs (S) (hs : 0<lam S) : 0<v S := hz.trans_le (h ▸ hge S hs)
  refine ⟨lam,ws,hp,hl,fun S _ => subset_univ S,hload,?_,?_,?_⟩
  · intro S e
    dsimp only [ws]; split <;> first | exact div_nonneg ((hw S).1 e) (by positivity) | rfl
  · intro S hs
    simp only [ws,if_pos (vs S hs),← sum_div]
    rw [show (∑ e∈S,W S e)=v S from (hw S).2.1,div_self (vs S hs).ne']
  · intro S hs B _
    simp only [ws,if_pos (vs S hs),← sum_div,← mul_div_assoc]
    have hsum : 0≤∑ e∈B,W S e := sum_nonneg fun e _ => (hw S).1 e
    apply le_trans _ ((hw S).2.2 B)
    exact (div_le_iff₀ (vs S hs)).mpr (by nlinarith [mul_le_mul_of_nonneg_right (h ▸ hge S hs : z≤v S) hsum])

private noncomputable def condition_cert {m n k : ℕ} {A : Finset (Fin m)} {v : Finset (Fin m) → ℝ}
    {z : ℝ} (C : Cert n A v z) (R : Finset (Fin m)) (hn : 0<n) (hk : 0<k)
    (hc : k+R.card ≤ n) : Cert k (A \ R) v z := by
  classical
  let T := univ.filter (fun S : Finset (Fin m) => Disjoint S R)
  let b := ∑ S∈T,C.w S
  let p (e : Fin m) : ℝ := if e∈R then 1 else 0
  have ecard (S : Finset (Fin m)) : (∑ e∈S,p e) = ((S∩R).card : ℝ) := by
    dsimp [p]; rw [← sum_filter]; simp [filter_mem_eq_inter]
  have hpp e : 0≤p e := by dsimp [p]; split <;> norm_num
  have price := expected_price p hpp C.w _ C.load
  simp_rw [ecard] at price
  rw [univ_inter,one_div_mul_eq_div] at price
  have keep : 1 ≤ ((R.card : ℝ)/n)+b := by
    have localb (S : Finset (Fin m)) : C.w S ≤ C.w S*(S∩R).card + (if S∈T then C.w S else 0) := by
      by_cases h : Disjoint S R
      · simp [T,h,Finset.disjoint_iff_inter_eq_empty.mp h]
      · have hn' : (S∩R).Nonempty := not_disjoint_iff_nonempty_inter.mp h
        have h1 : (1:ℝ) ≤ (S∩R).card := by exact_mod_cast card_pos.mpr hn'
        simp [T,h]
        nlinarith [mul_le_mul_of_nonneg_left h1 (C.pos S)]
    have hh := sum_le_sum (s:=univ) (fun S _ => localb S)
    simp only [C.total,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter] at hh
    dsimp only [b]; linarith
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hc' : (k:ℝ)+R.card ≤ n := by exact_mod_cast hc
  have low : (k:ℝ)/n ≤ b := by
    have h := (le_sub_iff_add_le').mpr hc'
    have h' := div_le_div_of_nonneg_right h hn'.le
    rw [sub_div,div_self hn'.ne'] at h'
    linarith
  have hb := (div_pos hk' hn').trans_le low
  let w (S : Finset (Fin m)) := if S∈T then C.w S/b else 0
  have ok (S) (h : 0<w S) : Disjoint S R ∧ 0<C.w S := by
    dsimp [w] at h
    split at h
    next hm => exact ⟨(mem_filter.mp hm).2,(div_pos_iff_of_pos_right hb).mp h⟩
    next => linarith
  refine ⟨w,C.W,fun S => ?_,?_,?_,?_,C.wpos,fun S hs => C.unit S (ok S hs).2,
    fun S hs => C.minor S (ok S hs).2⟩
  · dsimp [w]; split <;> first | exact div_nonneg (C.pos _) hb.le | rfl
  · dsimp [w]; rw [← sum_filter,filter_mem_eq_inter,univ_inter,← sum_div,show (∑ S∈T,C.w S)=b from rfl,div_self hb.ne']
  · intro S hs e he
    exact mem_sdiff.mpr ⟨C.inside S (ok S hs).2 he,disjoint_left.mp (ok S hs).1 he⟩
  · intro e
    apply le_trans (sum_le_sum (g:=fun S => C.w S/b) (fun S _ => by
      dsimp [w]; split <;> first | rfl | exact div_nonneg (C.pos _) hb.le))
    rw [← sum_div,div_le_iff₀ hb,one_div_mul_eq_div]
    apply (C.load e).trans
    apply (le_div_iff₀ hk').mpr
    simpa only [one_div_mul_eq_div] using low

private def itemMass {m n : ℕ} {A : Finset (Fin m)} {v : Finset (Fin m) → ℝ} {z : ℝ}
    (C : Cert n A v z) (e : Fin m) := ∑ S,C.w S*valAt (C.W S) S e
private lemma item_pos {m n : ℕ} {A : Finset (Fin m)} {v : Finset (Fin m) → ℝ} {z : ℝ}
    (C : Cert n A v z) (e : Fin m) : 0 ≤ itemMass C e :=
  sum_nonneg fun S _ => mul_nonneg (C.pos _) (by unfold valAt; split <;> first | exact C.wpos _ _ | rfl)
private lemma item_rep {m n : ℕ} {A : Finset (Fin m)} {v : Finset (Fin m) → ℝ} {z : ℝ}
    (C : Cert n A v z) (R : Finset (Fin m)) :
    (∑ e∈R,itemMass C e) = mass C.w C.W (fun S => S∩R) := by
  classical
  dsimp [mass,itemMass]; rw [sum_comm]; apply sum_congr rfl; intro S _
  rw [← mul_sum]; congr 1
  unfold valAt
  rw [← sum_filter,filter_mem_eq_inter,inter_comm]
private lemma item_total {m n : ℕ} {A : Finset (Fin m)} {v : Finset (Fin m) → ℝ} {z : ℝ}
    (C : Cert n A v z) : (∑ e∈A,itemMass C e) = 1 := by
  rw [item_rep,← C.total]
  apply sum_congr rfl; intro S _
  rcases (C.pos S).eq_or_lt with h|hs
  · simp [← h]
  · simp [inter_eq_left.mpr (C.inside S hs),C.unit S hs]

private lemma select_core {n m K : ℕ} (hK : 0<K) (U : Finset (Fin n)) (W : Finset (Fin m))
    (v : Fin n → Finset (Fin m) → ℝ) (z : Fin n → ℝ) (w : Fin n → Fin m → ℝ)
    (wp : ∀ i e,0≤w i e) (wt : ∀ i∈U,(∑ e∈W,w i e) ≤ 1)
    (δ : ℝ) (hδ : 0<δ) (small : (K:ℝ) ≤ δ*U.card)
    (dom : ∀ k≤K,target+δ < gammaF target K (1-δ) δ k)
    (access : ∀ i∈U,∀ M⊆W,∀ g : ℝ,target<g-δ → g-δ ≤ ∑ e∈M,w i e →
      ∀ p : Fin m → ℝ,(∀ e,0≤p e) → ∃ B⊆M,a*z i≤v i B ∧
      (∑ e∈B,p e) ≤ rate g δ K * ∑ e,p e)
    (W0 : Finset (Fin m)) (h0 : W0⊆W) (ku : K<U.card)
    (init : (1-δ)*U.card ≤ ∑ i∈U,∑ e∈W0,w i e) :
    ∃ V⊆U,V.card+K=U.card ∧ ∃ Q : Fin n → Finset (Fin m),
      (∀ i∈U \ V,Q i⊆W0 ∧ a*z i ≤ v i (Q i)) ∧
      ∀ i∈U \ V,∀ j∈U \ V,i≠j → Disjoint (Q i) (Q j) := by
  classical
  let u : ℝ := U.card
  have up : 0<u := by dsimp [u]; exact_mod_cast (show 0<U.card by omega)
  let g := gammaF target K (1-δ) δ
  have run (r : ℕ) (k : ℕ) (hk : 1≤k) (hkr : k+r=K+1)
      (A : Finset (Fin n)) (Ain : A⊆U) (ac : A.card+k=U.card+1)
      (M : Finset (Fin m)) (Min : M⊆W)
      (cur : k≤K → g k*u ≤ (∑ i∈A,∑ e∈M,w i e)+(k-1:ℝ)) :
      ∃ V⊆A,V.card+r=A.card ∧ ∃ Q : Fin n → Finset (Fin m),
        (∀ i∈A \ V,Q i⊆M ∧ a*z i ≤ v i (Q i)) ∧
        ∀ i∈A \ V,∀ j∈A \ V,i≠j → Disjoint (Q i) (Q j) := by
    induction r generalizing k A M with
    | zero => exact ⟨A,Subset.rfl,by omega,fun _ => ∅,by simp,by simp⟩
    | succ r ih =>
      have hn : k≤K := by omega
      have hgu := cur hn
      have gu := dom k hn
      have lower : target < g k-δ := by dsimp [g]; linarith
      have hkδ : (k:ℝ)-1 ≤ δ*u := by
        have lk : (k:ℝ)≤K := by exact_mod_cast hn
        change (K:ℝ) ≤ δ*u at small; linarith
      let s (i : Fin n) := ∑ e∈M,w i e
      have ane : A.Nonempty := card_pos.mp (by omega)
      obtain ⟨i,hi,maxi⟩ := exists_max_image A s ane
      have hsi : g k-δ ≤ s i := by
        have ps : 0 ≤ s i := sum_nonneg (fun e _ => wp _ _)
        have sumax := sum_le_sum (s:=A) maxi
        simp only [sum_const,nsmul_eq_mul] at sumax
        have le : (A.card : ℝ) ≤ u := by dsimp [u]; exact_mod_cast card_le_card Ain
        have large := sumax.trans (mul_le_mul_of_nonneg_right le ps)
        change g k*u ≤ (∑ i∈A,s i)+_ at hgu
        apply le_of_mul_le_mul_right (a:=u) _ up
        linarith only [hgu,hkδ,large]
      let p (e : Fin m) := if e∈M then ∑ j∈A,w j e else 0
      have pn e : 0≤p e := by dsimp [p]; split <;> first | exact sum_nonneg (fun j _ => wp j e) | rfl
      obtain ⟨B,hBM,hBv,hcost⟩ := access i (Ain hi) M Min (g k) lower hsi p pn
      have tot : (∑ e,p e)=∑ j∈A,s j := by dsimp [p,s]; rw [← sum_filter]; simp; rw [sum_comm]
      have used : (∑ e∈B,p e)=∑ j∈A,∑ e∈B,w j e := by
        calc _ = ∑ e∈B,∑ j∈A,w j e := sum_congr rfl (fun e he => if_pos (hBM he))
             _ = _ := sum_comm
      rw [tot,used] at hcost
      have next (hkn : k+1 ≤ K) :
          g (k+1)*u ≤ (∑ j∈A.erase i,∑ e∈M \ B,w j e)+((k+1:ℕ)-1:ℝ) := by
        let d := rate (g k) δ K
        have step : g (k+1) = (1-d)*g k := gamma_step _ _ _ _ hk
        have dp : 0≤d := (rate_pos hK lower).le
        have gp : 0<g k := by dsimp [g]; dsimp [target] at gu; linarith
        have frac : 0≤1-d := by
          have nextp := dom (k+1) hkn
          change target+δ < g (k+1) at nextp
          rw [step] at nextp
          by_contra! neg
          linarith [mul_neg_of_neg_of_pos neg gp, (by norm_num [target] : 0<target)]
        have spl (j : Fin n) : (∑ e∈M \ B,w j e)+(∑ e∈B,w j e)=s j := sum_sdiff hBM
        have ss := sum_congr (s₁:=A) rfl (fun j _ => spl j)
        rw [sum_add_distrib] at ss
        have removeeq := sum_erase_add (s:=A) (fun j => ∑ e∈M \ B,w j e) hi
        have cap : (∑ e∈M \ B,w i e) ≤ 1 := (sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans Min) (fun e _ _ => wp i e)).trans (wt i (Ain hi))
        change g k*u ≤ (∑ i∈A,s i)+_ at hgu
        change _ ≤ d*∑ i∈A,s i at hcost
        have hh := mul_le_mul_of_nonneg_left hgu frac
        have hkpos : (1:ℝ)≤ k := by exact_mod_cast hk
        rw [step,Nat.cast_add_one]
        nlinarith only [hh,hcost,ss,removeeq,cap,mul_nonneg dp (sub_nonneg.mpr hkpos)]
      obtain ⟨V,hV,nV,Q,hQ,hd⟩ := ih (k+1) (by omega) (by omega) (A.erase i) ((erase_subset _ _).trans Ain)
        (by rw [card_erase_of_mem hi]; have := card_pos.mpr ane; omega) (M \ B) (sdiff_subset.trans Min) next
      have iv : i ∉ V := fun hiv => (mem_erase.mp (hV hiv)).1 rfl
      let R (j : Fin n) := if j=i then B else Q j
      have rem {j} (hj : j∈A \ V) (hne : j≠i) : j∈A.erase i \ V :=
        mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne,(mem_sdiff.mp hj).1⟩,(mem_sdiff.mp hj).2⟩
      refine ⟨V,hV.trans (erase_subset _ _),by rw [card_erase_of_mem hi] at nV; have := card_pos.mpr ane; omega,R,?_,?_⟩
      · intro j hj
        by_cases h : j=i
        · subst j; simpa [R] using And.intro hBM hBv
        · simpa [R,h] using And.intro ((hQ j (rem hj h)).1.trans sdiff_subset) (hQ j (rem hj h)).2
      · intro j hj l hl hne
        by_cases hj' : j=i <;> by_cases hl' : l=i
        · exact (hne (hj'.trans hl'.symm)).elim
        · simp only [R,if_pos hj',if_neg hl']
          exact disjoint_left.mpr fun e he h => (mem_sdiff.mp ((hQ l (rem hl hl')).1 h)).2 he
        · simp only [R,if_neg hj',if_pos hl']
          exact disjoint_left.mpr fun e h he => (mem_sdiff.mp ((hQ j (rem hj hj')).1 h)).2 he
        · simpa [R,hj',hl'] using hd _ (rem hj hj') _ (rem hl hl') hne
  exact run K 1 le_rfl (by omega) U Subset.rfl rfl W0 h0 (fun _ => by simpa [g,gammaF,u] using init)

private lemma cheap_outer {m n : ℕ} (hn : 0<n) (v : Finset (Fin m) → ℝ) (hv : DSICHardRev.IsXOS v)
    (X Y W : Finset (Fin m)) (hw : X ∪ Y ∪ W = univ)
    (z : ℝ) (hz : z=anyPriceDual (1/(n:ℝ)) v univ) (hz0 : 0<z)
    (sm : ∀ e∈Y,v {e}<a*z) (p : Fin m → ℝ) (hp : ∀ e,0≤p e)
    (hp' : (X.card : ℝ)+Y.card/2+2*(∑ e,p e)<n) :
    ∃ B⊆W,2*a*z ≤ v B ∧ (∑ e∈B,p e)≤1/2 := by
  classical
  let c (e : Fin m) := (if e∈X then (1:ℝ) else 0)+(if e∈Y then (1/2:ℝ) else 0)+2*p e
  have cost (S : Finset (Fin m)) : (∑ e∈S,c e)=((S∩X).card : ℝ)+(S∩Y).card/2+2*(∑ e∈S,p e) := by
    dsimp [c]; rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← mul_sum]
    simp [filter_mem_eq_inter]; ring
  obtain ⟨lam,hl,hpos,hval,hload⟩ := attain (n:=n) v
  have le := expected_price c (fun e => by dsimp [c]; split_ifs <;> linarith [hp e]) lam _ hload
  rw [cost univ,univ_inter,univ_inter,one_div_mul_eq_div] at le
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  obtain ⟨S,hs,hc⟩ : ∃ S,0<lam S ∧ (∑ e∈S,c e)<1 := by
    by_contra! bad
    have hh := sum_le_sum (s:=univ) (f:=lam) (g:=fun S => lam S*(∑ e∈S,c e)) (fun S _ => by
      rcases (hpos S).eq_or_lt with h|h
      · simp [← h]
      · exact le_mul_of_one_le_right h.le (bad S h))
    rw [hl] at hh
    exact (not_le_of_gt ((div_lt_one hn').mpr hp')) (hh.trans le)
  rw [cost] at hc
  have non := sum_nonneg (s:=S) (fun e _ => hp e)
  have sx : S∩X=∅ := by
    apply card_eq_zero.mp
    by_contra! h
    have hh : (1:ℝ)≤(S∩X).card := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
    linarith [Nat.cast_nonneg (α:=ℝ) (S∩Y).card]
  have sy : (S∩Y).card ≤ 1 := by
    by_contra! h
    have hh : (2:ℝ)≤(S∩Y).card := by exact_mod_cast h
    linarith [Nat.cast_nonneg (α:=ℝ) (S∩X).card]
  have out : S \ W ⊆ S∩Y := by
    intro e he
    obtain ⟨he,hnw⟩ := mem_sdiff.mp he
    have hh : e∈X∪Y∪W := hw ▸ mem_univ _
    rcases mem_union.mp ((mem_union.mp hh).resolve_right hnw) with hx|hy
    · have : e∈S∩X := mem_inter.mpr ⟨he,hx⟩
      simp [sx] at this
    · exact mem_inter.mpr ⟨he,hy⟩
  obtain ⟨w,wp,wt,wm⟩ := supporting hv S
  have loss : (∑ e∈S \ W,w e) ≤ a*z := by
    apply (sum_le_sum_of_subset_of_nonneg out (fun e _ _ => wp e)).trans
    rcases (S∩Y).eq_empty_or_nonempty with h|ne
    · rw [h,sum_empty]; exact mul_nonneg (by norm_num [a]) hz0.le
    obtain ⟨e,ee⟩ := card_eq_one.mp (le_antisymm sy (card_pos.mpr ne))
    have he : e∈Y := (mem_inter.mp (ee ▸ mem_singleton_self _ : e∈S∩Y)).2
    rw [ee]; exact (wm _).trans (sm _ he).le
  refine ⟨S∩W,inter_subset_right,?_,?_⟩
  · have := sum_inter_add_sum_sdiff S W w
    have := hval S hs
    rw [← hz] at this
    have := wm (S∩W)
    dsimp [a] at *; linarith
  · apply (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun e _ _ => hp e)).trans
    linarith [Nat.cast_nonneg (α:=ℝ) (S∩X).card,Nat.cast_nonneg (α:=ℝ) (S∩Y).card]

private lemma part_sizes {m : ℕ} {A B C : Finset (Fin m)} (h : IsPartition3 A B C) :
    A.card+B.card+C.card=m := by
  obtain ⟨ab,ac,bc,h⟩ := h
  rw [← card_union_of_disjoint ab,← card_union_of_disjoint (disjoint_union_left.mpr ⟨ac,bc⟩),h,card_univ,Fintype.card_fin]

theorem solution : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/240 ∧ ∃ N : ℕ, ∀ (n : ℕ), N ≤ n → ∀ (m : ℕ), n ≤ m → ∀ (v : Fin n → Finset (Fin m) → ℝ),
    (∀ i, DSICHardRev.IsXOS (v i)) → ∀ (U₁ U₂ U₃ : Finset (Fin n)) (W₁ W₂ W₃ : Finset (Fin m)),
      IsCase4 (fun (i : Fin n) (e : Fin m) => (2751/10000 : ℝ) * AnyPriceShare.Bidding.anyPriceDual (1/(n:ℝ)) (v i) univ ≤ v i {e}) ε U₁ U₂ U₃ W₁ W₂ W₃ → ∃ P : Fin m → Fin n, ∀ i, (2751/10000 : ℝ) * AnyPriceShare.Bidding.anyPriceDual (1/(n:ℝ)) (v i) univ ≤ v i (AnyPriceShare.Bidding.allocBundle P i) := by
  classical
  obtain ⟨δ,hd,hd1,hnum⟩ := perturbed
  let ε := δ/60000
  refine ⟨ε,by dsimp [ε]; positivity,by dsimp [ε]; linarith,1,?_⟩
  intro n hn m hnm v hv U1 U2 U3 W1 W2 W3 hcase
  let z (i : Fin n) := anyPriceDual (1/(n:ℝ)) (v i) univ
  let E (i : Fin n) (e : Fin m) := a*z i ≤ v i {e}
  change IsCase4 E ε U1 U2 U3 W1 W2 W3 at hcase
  obtain ⟨hU,hW,⟨pairs,M1,hm1⟩,⟨hno2,hno3⟩,⟨dense,defic⟩,matchV⟩ := hcase
  simp only [Fintype.card_fin] at dense
  have ucard := part_sizes hU
  have wcard := part_sizes hW
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  let K := U2.card-W2.card
  have hK : 0<K := Nat.sub_pos_of_lt defic
  have ku : K<U2.card := by
    have pos : 0<(W2.card : ℝ) := (mul_pos (by dsimp [ε]; linarith : 0<1-60*ε) hn').trans_le dense
    have : 0<W2.card := by exact_mod_cast pos
    dsimp [K]; omega
  have ux : (U1.card : ℝ)+U2.card+U3.card=n := by exact_mod_cast ucard
  have wx : (W1.card : ℝ)=(U1.card : ℝ) := by exact_mod_cast pairs.symm
  have dreal : (W2.card : ℝ)<U2.card := by exact_mod_cast defic
  have dn := mul_le_mul_of_nonneg_right hd1.le hn'.le
  have major : (n:ℝ)/2 ≤ U2.card := by dsimp [ε] at dense; linarith
  have epsU : δ*n ≤ 2*δ*U2.card := by nlinarith [mul_le_mul_of_nonneg_left major hd.le]
  have kreal : (K:ℝ)=U2.card-(W2.card : ℝ) := Nat.cast_sub defic.le
  have ksmall : (K:ℝ) ≤ δ*U2.card := by
    dsimp [ε] at dense; linarith [Nat.cast_nonneg (α:=ℝ) U1.card,Nat.cast_nonneg (α:=ℝ) U3.card,mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) U2.card)]
  have u3small : 8*(U3.card:ℝ) ≤ δ*U2.card := by
    dsimp [ε] at dense; linarith [Nat.cast_nonneg (α:=ℝ) U1.card,mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) U2.card)]
  have wne : W3.Nonempty := card_pos.mp (by omega)
  obtain ⟨e0,he0⟩ := wne
  have pos2 (i) (hi : i∈U2) : 0<z i := by
    have small := lt_of_not_ge (hno2 i hi e0 he0)
    have hh := (xmono (hv i)).1 (empty_subset {e0})
    rw [(xmono (hv i)).2] at hh
    change v i {e0}<a*z i at small
    exact pos_of_mul_pos_right (hh.trans_lt small) (by norm_num [a])
  let R := W1∪W2
  have rem : univ \ R = W3 := by
    ext e
    have he : e∈R∪W3 := hW.2.2.2 ▸ mem_univ _
    have dj : Disjoint R W3 := disjoint_union_left.mpr ⟨hW.2.1,hW.2.2.1⟩
    simpa only [mem_sdiff,mem_univ,true_and] using (show e∉R ↔ e∈W3 from
      ⟨fun h => (mem_union.mp he).resolve_left h,fun h h' => disjoint_left.mp dj h' h⟩)
  have kr : K+R.card ≤ n := by dsimp [R,K]; rw [card_union_of_disjoint hW.1]; omega
  let C (i : Fin n) (hi : i∈U2) : Cert K W3 (v i) (z i) := rem ▸
    condition_cert (certificate (v i) (hv i) (z i) (pos2 i hi) rfl) R hn hK kr
  let w (i : Fin n) (e : Fin m) := if hi : i∈U2 then itemMass (C i hi) e else 0
  have wp i e : 0≤w i e := by dsimp [w]; split <;> first | exact item_pos _ _ | rfl
  have wt i (hi : i∈U2) : (∑ e∈W3,w i e)=1 := by simpa only [w,dif_pos hi] using item_total (C i hi)
  have wall i (hi : i∈U2) : (∑ e,w i e)=1 := by
    rw [← wt i hi]; symm
    apply sum_subset (subset_univ _)
    intro e _ he
    simp only [w,dif_pos hi,itemMass]
    apply sum_eq_zero; intro S _
    rcases ((C i hi).pos S).eq_or_lt with h|h
    · simp [← h]
    · simp [valAt,show e∉S from fun hh => he ((C i hi).inside S h hh)]
  let base (e : Fin m) := (∑ i∈U2,w i e)/8
  have bp e : 0≤base e := div_nonneg (sum_nonneg fun i _ => wp i e) (by norm_num)
  have bt : (∑ e,base e) = U2.card/8 := by
    dsimp [base]; rw [← sum_div,sum_comm]; congr 1
    calc _ = ∑ _i∈U2,(1:ℝ) := sum_congr rfl wall
         _ = _ := by simp
  obtain ⟨Q,hQ,hsep,hbig,hdam⟩ := welfare U3 W3 v hv (fun i => 2*a*z i) base bp (by
    intro i hi ht p hp hp'
    have zi : 0<z i := pos_of_mul_pos_right ht (by norm_num [a])
    apply cheap_outer hn _ (hv i) W1 W2 W3 hW.2.2.2 _ rfl zi (fun e he => lt_of_not_ge (hno3 i hi e (mem_union_left _ he))) p hp
    rw [bt] at hp'
    dsimp [ε] at dense; linarith [Nat.cast_nonneg (α:=ℝ) U1.card,Nat.cast_nonneg (α:=ℝ) U3.card])
  let used := U3.biUnion Q
  let free := W3 \ used
  have usedW : used⊆W3 := biUnion_subset.mpr hQ
  have dc : (∑ e∈used,base e) ≤ U3.card :=
    (sum_biUnion (s:=U3) (t:=Q) (f:=base) (fun i hi j hj hn => hsep i hi j hj hn)).le.trans hdam
  have initial : (1-δ)*U2.card ≤ ∑ i∈U2,∑ e∈free,w i e := by
    have splitw (i) (hi : i∈U2) : (∑ e∈free,w i e)+(∑ e∈used,w i e)=1 := (sum_sdiff usedW).trans (wt i hi)
    have hh := sum_congr (s₁:=U2) rfl splitw
    rw [sum_add_distrib] at hh
    simp only [sum_const,nsmul_eq_mul,mul_one] at hh
    dsimp only [base] at dc
    rw [← sum_div,sum_comm] at dc
    linarith
  have access (i) (hi : i∈U2) (A : Finset (Fin m)) (hA : A⊆W3) (g : ℝ) (hg : target<g-δ)
      (massb : g-δ ≤ ∑ e∈A,w i e) (p : Fin m → ℝ) (hp : ∀ e,0≤p e) :
      ∃ B⊆A,a*z i≤v i B ∧ (∑ e∈B,p e) ≤ rate g δ K*∑ e,p e := by
    rw [show (∑ e∈A,w i e)=mass (C i hi).w (C i hi).W (fun S => S∩A) by simp only [w,dif_pos hi,item_rep]] at massb
    obtain ⟨S,hs,B,sub,hb,cost⟩ := offer (C i hi) hK (pos2 i hi) (fun S => S∩A)
      (fun _ => inter_subset_left) (fun S _ e he => (lt_of_not_ge (hno2 i hi e (hA (mem_inter.mp he).2))).trans_le
        (mul_le_mul_of_nonneg_right (by norm_num [a,target] : a ≤ target) (pos2 i hi).le))
      g δ hg massb p hp
    refine ⟨B,sub.trans inter_subset_right,?_,by simpa only [p_sum] using cost⟩
    have hminor := (C i hi).minor S hs B (sub.trans inter_subset_left)
    nlinarith [mul_le_mul_of_nonneg_right (show a≤∑ e∈B,(C i hi).W S e from (by norm_num [a,target] : a≤target).trans hb) (pos2 i hi).le]
  obtain ⟨V,vu,vk,F,hF,fsep⟩ := select_core hK U2 W3 v z w wp (fun i hi => (wt _ hi).le)
    δ hd ksmall (hnum K hK) access free sdiff_subset ku initial
  obtain ⟨M2,hm2⟩ := matchV V vu (by dsimp [K] at vk; omega)
  have dU : Disjoint U1 V := hU.1.mono_right vu
  have dW : Disjoint W1 W2 := hW.1
  have hm : IsPerfectMatchingBetween E (U1∪V) (W1∪W2) (M1∪M2) := by
    have joinable {P Q : Finset (Fin n × Fin m)} (f : Fin n × Fin m → Fin n) (S T : Finset (Fin n))
        (h : Disjoint S T) (hp : ∀ x∈P,f x∈S) (hq : ∀ y∈Q,f y∈T) :
        ∀ x∈P,∀ y∈Q,f x≠f y := fun x hx y hy eq => disjoint_left.mp h (hp _ hx) (eq ▸ hq _ hy)
    have dl := joinable Prod.fst U1 V dU (fun p hp => (hm1.2.1 p hp).1) (fun p hp => (hm2.2.1 p hp).1)
    have dr {p} (hp : p∈M1) {q} (hq : q∈M2) : p.2 ≠ q.2 :=
      fun eq => disjoint_left.mp dW (hm1.2.1 p hp).2 (eq ▸ (hm2.2.1 q hq).2)
    refine ⟨⟨fun p hp => (mem_union.mp hp).elim (hm1.1.1 p) (hm2.1.1 p),?_,?_⟩,?_,?_,?_⟩
    · intro p hp q hq eq
      rcases mem_union.mp hp with h|h <;> rcases mem_union.mp hq with k|k
      exact hm1.1.2.1 _ h _ k eq
      exact (dl _ h _ k eq).elim
      exact (dl _ k _ h eq.symm).elim
      exact hm2.1.2.1 _ h _ k eq
    · intro p hp q hq eq
      rcases mem_union.mp hp with h|h <;> rcases mem_union.mp hq with k|k
      exact hm1.1.2.2 _ h _ k eq
      exact (dr h k eq).elim
      exact (dr k h eq.symm).elim
      exact hm2.1.2.2 _ h _ k eq
    · intro p hp
      rcases mem_union.mp hp with h|h
      exact ⟨mem_union_left _ (hm1.2.1 _ h).1,mem_union_left _ (hm1.2.1 _ h).2⟩
      exact ⟨mem_union_right _ (hm2.2.1 _ h).1,mem_union_right _ (hm2.2.1 _ h).2⟩
    · intro i hi
      rcases mem_union.mp hi with h|h
      · obtain ⟨p,hp,he⟩ := hm1.2.2.1 i h
        exact ⟨p,mem_union_left _ hp,he⟩
      · obtain ⟨p,hp,he⟩ := hm2.2.2.1 i h
        exact ⟨p,mem_union_right _ hp,he⟩
    · intro e he
      rcases mem_union.mp he with h|h
      · obtain ⟨p,hp,heq⟩ := hm1.2.2.2 e h
        exact ⟨p,mem_union_left _ hp,heq⟩
      · obtain ⟨p,hp,heq⟩ := hm2.2.2.2 e h
        exact ⟨p,mem_union_right _ hp,heq⟩
  let B (i : Fin n) := if i∈U3 then Q i else F i
  have rest {i} (h : i ∉ U1∪V) (h3 : i ∉ U3) : i∈U2 \ V := by
    have he : i∈U1∪U2∪U3 := hU.2.2.2 ▸ mem_univ _
    exact mem_sdiff.mpr ⟨(mem_union.mp ((mem_union.mp he).resolve_right h3)).resolve_left (fun h1 => h (mem_union_left _ h1)),
      fun h2 => h (mem_union_right _ h2)⟩
  have ignore {i j} (hi : i∈U3) (hj : j∈U2 \ V) : Disjoint (Q i) (F j) :=
    disjoint_left.mpr fun e h e' => (mem_sdiff.mp ((hF _ hj).1 e')).2 (mem_biUnion.mpr ⟨i,hi,h⟩)
  apply finish_matching hn v (fun i => (xmono (hv i)).1) (fun i => a*z i) _ _ _ hm B
  · intro i hi
    refine (disjoint_union_left.mpr ⟨hW.2.1,hW.2.2.1⟩).mono_right ?_
    dsimp [B]
    split
    next h => exact hQ i h
    next h => exact (hF _ (rest hi h)).1.trans sdiff_subset
  · intro i hi j hj hne
    by_cases h : i∈U3 <;> by_cases h' : j∈U3 <;> simp only [B,if_pos,if_neg,h,h']
    exact hsep _ h _ h' hne
    exact ignore h (rest hj h')
    exact (ignore h' (rest hi h)).symm
    exact fsep _ (rest hi h) _ (rest hj h') hne
  · intro i hi
    dsimp [B]
    split
    next h => exact (show a*z i=2*a*z i/2 by ring).le.trans (hbig i h)
    next h => exact (hF i (rest hi h)).2
