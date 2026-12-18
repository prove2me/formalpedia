-- Prove2me | solution 1 for LaborFisherCE.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:28:21.522481+00:00
-- url     : https://prove2.me/submissions/34d421f3-76bf-4cf5-9704-757de817be63

import Theorems.hex_30.hex_52.Thm_LaborFisherCE_reachable_invariant
import Theorems.hex_2b.hex_64.Thm_LaborFisherCE_lemma_5
import Definitions.hex_e7.hex_1d.Def_LaborFisherCE_Algorithm1
open LaborFisherCE Finset Classical

private lemma power_bound {k : ℕ} (hk : 2 ≤ k) : (1/3:ℝ) ≤ (1-1/(k:ℝ))^(k-1) := by
  have h : 1 < (k:ℝ) := by exact_mod_cast (show 1<k by omega)
  have h' : (0:ℝ)<k-1 := by linarith
  have hc : ((k-1:ℕ):ℝ)=(k:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; simp
  let a := 1+1/((k:ℝ)-1)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : a ^ (k-1) ≤ Real.exp 1 := by
    calc
      _ ≤ (Real.exp (1/((k:ℝ)-1)))^(k-1) := pow_le_pow_left₀ ha
        (by simpa [a,add_comm] using Real.add_one_le_exp (1/((k:ℝ)-1))) _
      _ = _ := by rw [← Real.exp_nat_mul,hc]; field_simp
  have he : (1-1/(k:ℝ))*a=1 := by dsimp [a]; field_simp; ring
  have he' := congrArg (fun q : ℝ => q^(k-1)) he
  simp only [mul_pow,one_pow] at he'
  have hn : 0 ≤ (1-1/(k:ℝ))^(k-1) := by
    apply pow_nonneg
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr h.le)
  nlinarith [mul_nonneg hn (sub_nonneg.mpr (hb.trans Real.exp_one_lt_three.le))]

private lemma gap_bound {k : ℕ} (hk : 2 ≤ k) (d : Fin k → ℝ) (S : Finset (Fin k))
    (hS : IsLargeSurplusSet k d S) (M : ℝ) (hM : 0 ≤ M) (hub : ∀ l, d l ≤ M)
    (hmax : ∃ l, d l = M) :
    (∀ l ∈ S, M/3 ≤ d l) ∧
    ∀ l ∈ S, ∀ r ∉ S, d r < (1-1/(k:ℝ))*d l := by
  classical
  let q := 1-1/(k:ℝ)
  have h : 1 < (k:ℝ) := by exact_mod_cast (show 1<k by omega)
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one (by positivity)).mpr h.le)
  have hq' : q ≤ 1 := by dsimp [q]; linarith [show (0:ℝ) ≤ 1/k by positivity]
  obtain ⟨S₀,hinit,hgrow,hstop⟩ := hS
  constructor
  · clear hstop
    obtain ⟨m,hm⟩ := hmax
    have head : S₀.Nonempty := ⟨m,(hinit m).2 (by simpa [hm] using hub)⟩
    have H : S.Nonempty ∧ ∀ l ∈ S, q^(S.card-1)*M ≤ d l := by
      induction hgrow with
      | refl =>
        refine ⟨head,fun l hl => ?_⟩
        have hw := (hinit l).1 hl m
        have := pow_le_one₀ hq hq' (n := S₀.card-1)
        nlinarith [mul_le_mul_of_nonneg_right this hM]
      | @tail Z W hg step ih =>
        obtain ⟨t,ht,_,⟨l,hl,hd⟩,rfl⟩ := step
        refine ⟨insert_nonempty _ _,?_⟩
        intro r hr
        rw [card_insert_of_notMem ht,Nat.add_sub_cancel]
        have Hc := card_pos.mpr ih.1
        have pow_step {N : ℕ} (hn : 0<N) : q^N = q*q^(N-1) := by
          cases N <;> simp_all [pow_succ,mul_comm]
        rw [pow_step Hc]
        rcases mem_insert.mp hr with rfl|hr
        · calc
            _ = q*(q^(_-1)*M) := by ring
            _ ≤ q*d l := mul_le_mul_of_nonneg_left (ih.2 l hl) hq
            _ ≤ _ := hd
        · have hnon := mul_nonneg (pow_nonneg hq (Z.card-1)) hM
          nlinarith [mul_le_mul_of_nonneg_right hq' hnon, ih.2 r hr]
    have hc : S.card ≤ k := (card_le_univ S).trans_eq (Fintype.card_fin k)
    have Hpow := pow_le_pow_of_le_one hq hq' (Nat.sub_le_sub_right hc 1)
    intro l hl
    have hb := (power_bound hk).trans Hpow
    nlinarith [mul_le_mul_of_nonneg_right hb hM,H.2 l hl]
  · intro l hl r hr
    by_contra! hn
    obtain ⟨t,ht,ht'⟩ := exists_max_image Sᶜ d ⟨r,mem_compl.mpr hr⟩
    exact hstop ⟨insert t S,t,mem_compl.mp ht,fun r hr => ht' r (mem_compl.mpr hr),
      ⟨l,hl,hn.trans (ht' _ (mem_compl.mpr hr))⟩,rfl⟩
private lemma decrease {k : ℕ} (hk : 2 ≤ k) (d v : Fin k → ℝ) (S : Finset (Fin k))
    (hs : IsLargeSurplusSet k d S) (hsum : ∑ l, d l = 0) (vsum : ∑ l, v l = 0)
    (hlow : ∀ l ∈ S, lamStar k * d l ≤ v l) (hup : ∀ l ∈ S, v l ≤ d l)
    (hout : ∀ l ∉ S, d l ≤ v l) (hit : ∃ l ∈ S, v l = lamStar k*d l)
    (hpos : ∀ l ∈ S, 0 < d l) :
    ∑ l, (v l)^2 ≤ (1-0.01/(k:ℝ)^7)*∑ l, (d l)^2 := by
  classical
  obtain ⟨l,hl,heq⟩ := hit
  obtain ⟨r,_,hr⟩ := exists_max_image univ d ⟨l,mem_univ _⟩
  obtain ⟨q,hq,hmin⟩ := exists_min_image S d ⟨l,hl⟩
  let m := d q
  let M := d r
  have hM : 0 ≤ M := (hpos l hl).le.trans (hr l (mem_univ _))
  have hm : 0 < m := hpos q hq
  obtain ⟨gap,sep⟩ := gap_bound hk d S hs M hM (fun t => hr t (mem_univ _)) ⟨r,rfl⟩
  have hratio : M ≤ 3*m := by linarith [gap q hq]
  let a t := d t-v t
  let b t := v t-d t
  let A := ∑ t ∈ S, a t
  have aa t (ht : t ∈ S) : 0 ≤ a t := sub_nonneg.mpr (hup t ht)
  have bb t (ht : t ∈ Sᶜ) : 0 ≤ b t := sub_nonneg.mpr (hout t (mem_compl.mp ht))
  have hb : ∑ t ∈ Sᶜ, b t = A := by
    have H : ∑ t, b t = 0 := by simpa [b,sum_sub_distrib,hsum,vsum]
    have H' : ∑ t ∈ S, b t = -A := by simp [b,a,A,← sum_neg_distrib]
    rw [← sum_add_sum_compl S,H'] at H; linarith
  have hA : 0 ≤ A := sum_nonneg aa
  have K : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have Kp : 0 < (k:ℝ) := by linarith
  let c := 0.09/(k:ℝ)^4
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have huA : A ≤ (k:ℝ)*c*M := calc
    _ ≤ ∑ _t ∈ S, c*M := sum_le_sum fun t ht => by
      have H := hlow t ht
      change (1-c)*d t ≤ v t at H
      dsimp [a]; nlinarith [mul_le_mul_of_nonneg_left (hr t (mem_univ _)) hc]
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      rw [mul_assoc]
      gcongr
      exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin k)
  have hlA : c*m ≤ A := calc
    _ ≤ c*d l := mul_le_mul_of_nonneg_left (hmin l hl) hc
    _ = a l := by dsimp [a]; rw [heq]; change _ = d l-(1-c)*d l; ring
    _ ≤ A := single_le_sum aa hl
  have boundA : 2*A ≤ m/k := by
    apply (le_div_iff₀ Kp).mpr
    have H := mul_le_mul_of_nonneg_right (huA.trans (mul_le_mul_of_nonneg_left hratio (mul_nonneg Kp.le hc))) Kp.le
    dsimp [c] at H
    field_simp at H
    have h₂ : (1:ℝ) ≤ (k:ℝ)^2 := one_le_pow₀ K
    have h₄ : (k:ℝ)^2 ≤ (k:ℝ)^4 := by nlinarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg (k:ℝ))]
    have hk2 : 0 < (k:ℝ)^2 := by positivity
    apply le_of_mul_le_mul_right (a := (k:ℝ)^3) _ (by positivity)
    nlinarith [mul_nonneg hm.le (sub_nonneg.mpr h₄),mul_nonneg hm.le hk2.le]
  have ineq (t) (ht : t ∈ S) : (v t)^2 - (d t)^2 ≤ (A-2*m)*a t := by
    have h := single_le_sum aa ht
    have hh := aa t ht
    have h' := hmin t ht
    change a t ≤ A at h
    have := mul_le_mul_of_nonneg_right h hh
    have := mul_le_mul_of_nonneg_right h' hh
    dsimp [a,m] at *; nlinarith
  have outq (t) (ht : t ∈ Sᶜ) : (v t)^2 - (d t)^2 ≤ (A+2*((1-1/(k:ℝ))*m))*b t := by
    have h := (single_le_sum bb ht).trans_eq hb
    have hh := bb t ht
    have h' := (sep q hq t (mem_compl.mp ht)).le
    have := mul_le_mul_of_nonneg_right h hh
    have := mul_le_mul_of_nonneg_right h' hh
    dsimp [b,m] at *; nlinarith
  have total : ∑ t, (v t)^2 - ∑ t, (d t)^2 ≤ -(m/(k:ℝ))*A := by
    have I := sum_le_sum ineq
    have O := sum_le_sum outq
    rw [← mul_sum] at I O
    rw [hb] at O
    change _ ≤ (A-2*m)*A at I
    have HH := add_le_add I O
    rw [sum_add_sum_compl,sum_sub_distrib] at HH
    nlinarith [mul_le_mul_of_nonneg_right boundA hA,
      show 1/(k:ℝ)*m = m/k by ring]
  have hsq := lemma_5 k hk d hsum M (fun t => hr t (mem_univ _)) ⟨r,rfl⟩
  have hphi : ∑ t, (d t)^2 ≤ (k:ℝ)^2 * (9*m^2) := by
    calc
      _ ≤ (k:ℝ)*((k:ℝ)-1)*M^2 := hsq
      _ ≤ (k:ℝ)^2*M^2 := by nlinarith [mul_nonneg Kp.le (sq_nonneg M)]
      _ ≤ _ := by gcongr; nlinarith [sq_nonneg (3*m-M),mul_nonneg (sub_nonneg.mpr hratio) (add_nonneg (by positivity : 0≤3*m) hM)]
  have Hfinal : 0.01/(k:ℝ)^7 * ∑ t, (d t)^2 ≤ (m/(k:ℝ))*A := by
    calc
      _ ≤ 0.01/(k:ℝ)^7 * ((k:ℝ)^2*(9*m^2)) := mul_le_mul_of_nonneg_left hphi (by positivity)
      _ = (m/(k:ℝ))*(c*m) := by dsimp [c]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlA (by positivity)
  linarith
private def transfer {n k} (z : Fin n → Fin k → ℝ) (i : Fin n) (l r : Fin k) (a : ℝ)
    (j t) := if j=i ∧ t=l then z i l-a else if j=i ∧ t=r then z i r+a else z j t

private lemma tr_repr {n k} (z : Fin n → Fin k → ℝ) (i l r) (d : ℝ) (hne : l ≠ r) (j t) :
    transfer z i l r d j t = z j t + (if j=i ∧ t=r then d else 0) -
      (if j=i ∧ t=l then d else 0) := by
  unfold transfer
  split_ifs <;> grind

private lemma tr_row {n k} (z : Fin n → Fin k → ℝ) (i l r) (d : ℝ) (hne : l ≠ r) j :
    ∑ t, transfer z i l r d j t = ∑ t, z j t := by
  simp_rw [tr_repr z i l r d hne]
  by_cases h : j=i <;> simp [h,sum_add_distrib,sum_sub_distrib]

private lemma tr_col {n k} (z : Fin n → Fin k → ℝ) (i l r) (d : ℝ) (hne : l ≠ r) t :
    ∑ j, transfer z i l r d j t = (∑ j, z j t) + (if t=r then d else 0) -
      (if t=l then d else 0) := by
  simp_rw [tr_repr z i l r d hne]
  by_cases h : t=r <;> by_cases h' : t=l <;> simp [h,h',hne,hne.symm,sum_add_distrib,sum_sub_distrib]

private lemma tr_nn {n k} {z : Fin n → Fin k → ℝ} (hn : ∀ j t, 0 ≤ z j t) (i l r)
    {d : ℝ} (hd : 0 ≤ d) (hub : d ≤ z i l) j t : 0 ≤ transfer z i l r d j t := by
  unfold transfer
  split_ifs <;> first | exact sub_nonneg.mpr hub | exact add_nonneg (hn _ _) hd | exact hn _ _

private lemma tr_edges {n k} {z : Fin n → Fin k → ℝ} {P : Fin n → Fin k → Prop}
    (hedge : ∀ j t, 0 < z j t → P j t) {i l r d} (hd : 0 ≤ d) (h : P i r) j t
    (hpos : 0 < transfer z i l r d j t) : P j t := by
  unfold transfer at hpos
  split_ifs at hpos with h₁ h₂
  · obtain ⟨rfl,rfl⟩ := h₁
    exact hedge _ _ (by linarith)
  · obtain ⟨rfl,rfl⟩ := h₂
    exact h
  · exact hedge _ _ hpos

private def amount {k} (d bar : Fin k → ℝ) (lam : ℝ) (l) (z : ℝ) :=
  min z (d l - lam*bar l)

private def moved {k} (d : Fin k → ℝ) (l r) (a : ℝ) (t : Fin k) :=
  d t + (if t=r then a else 0) - (if t=l then a else 0)

private lemma surplus_spend {n m k} (s : AlgState n m k) (lam i l r) (hne : l ≠ r) :
    let d := surplus s.b s.e
    let a := amount d s.Δbar lam l (s.b i l)
    surplus (spendMove lam s i l r).b (spendMove lam s i l r).e = moved d l r a := by
  intro d a
  funext t
  change (∑ j, transfer s.b i l r a j t) - ∑ j, s.e j t = _
  rw [tr_col _ _ _ _ _ hne]
  unfold moved d surplus; ring

private lemma surplus_earn {n m k} (s : AlgState n m k) (lam j l r) (hne : l ≠ r) :
    let d := surplus s.b s.e
    let a := amount d s.Δbar lam l (s.e j r)
    surplus (earnMove lam s j l r).b (earnMove lam s j l r).e = moved d l r a := by
  intro d a
  funext t
  change (∑ i, s.b i t) - ∑ i, transfer s.e j r l a i t = _
  rw [tr_col _ _ _ _ _ hne.symm]
  unfold moved d surplus; ring

private lemma sum_surplus {n m k} {M : LinearMarket n m k} (hm : M.Standing) {s : AlgState n m k}
    (hb : ∀ i, ∑ l, s.b i l = M.B i) (he : ∀ j, ∑ l, s.e j l = M.E j) :
    ∑ l, surplus s.b s.e l = 0 := by
  simp only [surplus,sum_sub_distrib]
  rw [sum_comm,sum_comm (s := (univ : Finset (Fin k))) (t := (univ : Finset (Fin m)))]
  simp_rw [hb,he]
  exact sub_eq_zero.mpr hm.1.2.2.2.2.2


private noncomputable def rate (k : ℕ) : ℝ := 1-0.01/(k:ℝ)^7

private lemma parameters {k : ℕ} (h : 0<k) : 0 < lamStar k ∧ lamStar k < 1 ∧ 0 < rate k := by
  have H : (1:ℝ) ≤ k := by exact_mod_cast h
  have hp : 0 < (k:ℝ) := by positivity
  have H4 : 1 ≤ (k:ℝ)^4 := one_le_pow₀ H
  have H7 : 1 ≤ (k:ℝ)^7 := one_le_pow₀ H
  unfold lamStar rate
  constructor
  · exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  · exact ⟨sub_lt_self _ (by positivity),sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))⟩

private def weight {n m k} (s : AlgState n m k) : ℝ :=
  if s.phase = Phase.check ∨ s.phase = Phase.done then potential s else ∑ l, (s.Δbar l)^2

private lemma finish {k} (hk : 0<k) {S bar d} (hc : @Corridor k S bar d (lamStar k)) {l r}
    (hl : l ∈ S) (hr : r ∉ S) {a : ℝ} (ha : 0 ≤ a) (hub : a ≤ d l-lamStar k*bar l)
    (heq : moved d l r a l = lamStar k * bar l) (hsum : ∑ t, moved d l r a t = 0) :
    ∑ t, (moved d l r a t)^2 ≤ rate k * ∑ t, (bar t)^2 := by
  have hdiff : l ≠ r := fun h => hr (h ▸ hl)
  have hk' : 2 ≤ k := by
    by_contra! H
    have : k=1 := by omega
    subst k
    exact hdiff (Subsingleton.elim _ _)
  apply decrease hk' bar _ S hc.large hc.sum_zero hsum _ _ _ ⟨l,hl,heq⟩ hc.pos
  · intro t ht
    have H : t≠r := fun h => hr (h ▸ ht)
    by_cases he : t=l
    · simpa [he,heq]
    · simpa [moved,H,he] using (hc.lower t ht).le
  · intro t ht
    have H : t≠r := fun h => hr (h ▸ ht)
    by_cases he : t=l <;> simp [moved,he,H,hdiff] <;> linarith [hc.upper t ht,hc.upper l hl]
  · intro t ht
    have H : t≠l := fun h => ht (h ▸ hl)
    by_cases he : t=r <;> simp [moved,he,H,hdiff.symm] <;> linarith [hc.outside t ht,hc.outside r hr]

private lemma step_weight {n m k} (M : LinearMarket n m k) (hm : M.Standing) (ha : M.Assumption1)
    {eps : ℝ} (heps : 0<eps) {s s'} (hs : Reachable M eps (lamStar k) s)
    (st : Step M eps (lamStar k) s s') : s.iter ≤ s'.iter ∧
    weight s' ≤ rate k^(s'.iter-s.iter)*weight s := by
  have h := reachable_invariant M hm ha heps (parameters hm.1.2.2.1).2.1 s hs
  have h' := reachable_invariant M hm ha heps (parameters hm.1.2.2.1).2.1 s' (hs.tail st)
  have sum' := sum_surplus hm h'.br h'.er
  cases st with
  | stop ph _ => simp [weight,ph,potential]
  | start S ph _ _ => simp [weight,ph,potential]
  | spendEnd ph _ => simp [weight,ph]
  | earnEnd ph _ => simp [weight,ph]
  | price a ph _ _ _ => simp [weight,ph]
  | spend i l r ph hm' =>
    obtain ⟨hl,hr,hpos,_⟩ := hm'
    have hdiff : l ≠ r := fun h => hr (h ▸ hl)
    have corr := h.corr (by simp [ph]) (by simp [ph])
    let d := surplus s.b s.e
    let a := amount d s.Δbar (lamStar k) l (s.b i l)
    let u := spendMove (lamStar k) s i l r
    have he := surplus_spend s (lamStar k) i l r hdiff
    have Hph : u.phase = if surplus u.b u.e l = lamStar k * s.Δbar l then Phase.check else Phase.spend := rfl
    have Hit : u.iter = if surplus u.b u.e l = lamStar k * s.Δbar l then s.iter+1 else s.iter := rfl
    change s.iter ≤ u.iter ∧ weight u ≤ rate k^(u.iter-s.iter)*weight s
    by_cases H : surplus u.b u.e l = lamStar k*s.Δbar l
    · have fin := finish hm.1.2.2.1 corr hl hr (a := a)
        (le_min hpos.le (sub_nonneg.mpr (corr.lower l hl).le)) (min_le_right ..)
        ((congrFun he l).symm.trans H) (he ▸ sum')
      change surplus u.b u.e = moved d l r a at he
      simpa [weight,Hph,Hit,H,ph,potential,he] using fin
    · simp [weight,Hph,Hit,H,ph]; rfl
  | earn j l r ph hm' =>
    obtain ⟨hl,hr,hpos,_⟩ := hm'
    have hdiff : l ≠ r := fun h => hr (h ▸ hl)
    have corr := h.corr (by simp [ph]) (by simp [ph])
    let d := surplus s.b s.e
    let a := amount d s.Δbar (lamStar k) l (s.e j r)
    let u := earnMove (lamStar k) s j l r
    have he := surplus_earn s (lamStar k) j l r hdiff
    have Hph : u.phase = if surplus u.b u.e l = lamStar k * s.Δbar l then Phase.check else Phase.earn := rfl
    have Hit : u.iter = if surplus u.b u.e l = lamStar k * s.Δbar l then s.iter+1 else s.iter := rfl
    change s.iter ≤ u.iter ∧ weight u ≤ rate k^(u.iter-s.iter)*weight s
    by_cases H : surplus u.b u.e l = lamStar k*s.Δbar l
    · have fin := finish hm.1.2.2.1 corr hl hr (a := a)
        (le_min hpos.le (sub_nonneg.mpr (corr.lower l hl).le)) (min_le_right ..)
        ((congrFun he l).symm.trans H) (he ▸ sum')
      change surplus u.b u.e = moved d l r a at he
      simpa [weight,Hph,Hit,H,ph,potential,he] using fin
    · simp [weight,Hph,Hit,H,ph]; rfl

private lemma path_weight {n m k} (M : LinearMarket n m k) (hm : M.Standing) (ha : M.Assumption1)
    {eps : ℝ} (heps : 0<eps) {s t : AlgState n m k} (hs : Reachable M eps (lamStar k) s)
    (h : Relation.ReflTransGen (Step M eps (lamStar k)) s t) :
    s.iter ≤ t.iter ∧ weight t ≤ rate k^(t.iter-s.iter)*weight s := by
  induction h with
  | refl => simp
  | @tail t u H st ih =>
    obtain ⟨h₁,h₂⟩ := step_weight M hm ha heps (hs.trans H) st
    refine ⟨ih.1.trans h₁, h₂.trans ?_⟩
    rw [show u.iter-s.iter=(u.iter-t.iter)+(t.iter-s.iter) by omega,pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2 (pow_nonneg (parameters hm.1.2.2.1).2.2.le _)

theorem solution {n m k : ℕ} (M : LinearMarket n m k) (hM : M.Standing) (hA : M.Assumption1)
    (hInt : M.IntegralEndowments) (ε : ℝ) (hε : 0 < ε) (s s' : AlgState n m k)
    (hs : Reachable M ε (lamStar k) s)
    (hss' : Relation.ReflTransGen (Step M ε (lamStar k)) s s')
    (hph : s.phase = Phase.check) (hph' : s'.phase = Phase.check) (hit : s'.iter = s.iter + 1) :
    potential s' ≤ (1 - 0.01 / (k : ℝ) ^ 7) * potential s := by
  simpa [weight,hph,hph',rate,hit] using (path_weight M hM hA hε hs hss').2
