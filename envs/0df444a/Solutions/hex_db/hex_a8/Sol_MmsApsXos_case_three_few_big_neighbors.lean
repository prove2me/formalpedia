-- Prove2me | solution 1 for MmsApsXos.case_three_few_big_neighbors
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:10:46.022521+00:00
-- url     : https://prove2.me/submissions/9b00c5b1-df81-447c-ad27-9f3be04a0d5f

import Definitions.hex_17.hex_e4.Def_MmsApsXos_Shares
import Definitions.hex_65.hex_33.Def_MmsApsXos_Bipartite
open Finset MmsApsXos AnyPriceShare.Bidding
noncomputable section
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

private lemma affordable {m n : ℕ} (hn : 0<n) (k : ℕ) (hk : 0<k)
    (W : Finset (Fin m)) (hc : (W.card : ℝ)=n-(k:ℝ))
    (v : Finset (Fin m) → ℝ) (hv : DSICHardRev.IsXOS v) (z : ℝ) (hz : 0<z)
    (deg : ((univ.filter (fun e : Fin m => a*z ≤ v {e})).card : ℝ) ≤ n-3*(k:ℝ))
    (lam : Finset (Fin m) → ℝ) (tot : ∑ S,lam S=1) (pos : ∀ S,0≤lam S)
    (val : ∀ S,0<lam S → z ≤ v S)
    (load : ∀ e, ∑ S ∈ univ.filter (fun S : Finset (Fin m) => e∈S),lam S ≤ 1/(n:ℝ))
    (p : Fin m → ℝ) (hp : ∀ e,0≤p e) (budget : (∑ e,p e) ≤ k) :
    ∃ B ⊆ univ \ W, (1-a)*z ≤ v B ∧ (∑ e∈B,p e) ≤ 1/2 := by
  classical
  let G := univ.filter (fun e : Fin m => a*z ≤ v {e})
  let c (e : Fin m) : ℝ := (if e∈W then 1 else 0) + (if e∈G then 1 else 0)
  let C (S : Finset (Fin m)) := ∑ e∈S,c e
  have rep (S : Finset (Fin m)) : C S = ((S∩W).card : ℝ) + (S∩G).card := by
    dsimp [C,c]; rw [sum_add_distrib,← sum_filter,← sum_filter]
    simp [filter_mem_eq_inter]
  have cn e : 0 ≤ c e := by dsimp [c]; split_ifs <;> norm_num
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have ec : (∑ S,lam S*C S) ≤ 2-4*(k:ℝ)/n := by
    apply (expected_price c cn lam _ load).trans
    change 1/(n:ℝ)*C univ ≤ _
    rw [rep,univ_inter,univ_inter,hc,one_div_mul_eq_div]
    apply (div_le_iff₀ hn').mpr
    have hc' : (n:ℝ)-k+G.card ≤ 2*(n:ℝ)-4*k := by dsimp [G]; linarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hc' hn'.le]
  let T := univ.filter (fun S => 0<lam S ∧ C S ≤ 1)
  have mass : 2*(k:ℝ)/n ≤ ∑ S∈T,lam S := by
    have unit (S : Finset (Fin m)) : lam S ≤ lam S*C S/2 + (if S∈T then lam S else 0) := by
      by_cases h : S∈T
      · rw [if_pos h]; linarith [mul_nonneg (pos S) (sum_nonneg (s:=S) (fun e _ => cn e))]
      rw [if_neg h]
      rcases (pos S).eq_or_lt with h0|hpos
      · simp [← h0]
      have large : 1 < C S := lt_of_not_ge (fun hs => h (mem_filter.mpr ⟨mem_univ _,hpos,hs⟩))
      rw [rep] at large ⊢
      have hnats : 1 < (S∩W).card + (S∩G).card := by exact_mod_cast large
      have real2 : (2:ℝ) ≤ ((S∩W).card : ℝ) + (S∩G).card := by exact_mod_cast hnats
      nlinarith [mul_le_mul_of_nonneg_left real2 (pos S)]
    have hh := sum_le_sum (s:=univ) (fun S _ => unit S)
    simp only [sum_add_distrib,← sum_div,tot,← sum_filter,filter_mem_eq_inter,univ_inter] at hh
    rw [mul_div_assoc] at ec ⊢
    linarith
  have masspos : 0 < ∑ S∈T,lam S := (div_pos (by positivity) hn').trans_le mass
  have ne : T.Nonempty := by by_contra! h; simp [h] at masspos
  have ecost : (∑ S∈T,lam S*(∑ e∈S,p e)) ≤ k/(n:ℝ) := by
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun S _ _ => mul_nonneg (pos S) (sum_nonneg (fun e _ => hp e)))).trans
    exact (expected_price p hp lam _ load).trans ((mul_le_mul_of_nonneg_left budget (by positivity)).trans_eq (one_div_mul_eq_div ..))
  obtain ⟨S,hS,cheap⟩ : ∃ S∈T, (∑ e∈S,p e) ≤ 1/2 := by
    by_contra! h
    have lt := sum_lt_sum_of_nonempty ne (fun S hS => mul_lt_mul_of_pos_left (h S hS) (mem_filter.mp hS).2.1)
    rw [← sum_mul] at lt
    rw [mul_div_assoc] at mass
    linarith
  obtain ⟨hs,hs'⟩ := (mem_filter.mp hS).2
  refine ⟨S \ W,fun e h => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp h).2⟩,?_,
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun e _ _ => hp e)).trans cheap⟩
  obtain ⟨w,hw,hvS,hminor⟩ := supporting hv S
  have hcut : (∑ e ∈ S∩W,w e) ≤ a*z := by
    rw [rep] at hs'
    rcases (S∩W).eq_empty_or_nonempty with h|he
    · rw [h,sum_empty]; exact mul_nonneg (by norm_num) hz.le
    have cpos := card_pos.mpr he
    have cards : (S∩W).card+(S∩G).card ≤ 1 := by exact_mod_cast hs'
    obtain ⟨e,ee⟩ := card_eq_one.mp (show (S∩W).card=1 by omega)
    have es : e∈S := (mem_inter.mp (ee ▸ mem_singleton_self _ : e ∈ S∩W)).1
    have eg : e ∉ G := fun hh => by have := card_pos.mpr (show (S∩G).Nonempty from ⟨e,mem_inter.mpr ⟨es,hh⟩⟩); omega
    have small : v {e} < a*z := lt_of_not_ge (fun h => eg (mem_filter.mpr ⟨mem_univ _,h⟩))
    rw [ee]; exact (hminor _).trans small.le
  have hsum := sum_inter_add_sum_sdiff S W w
  have := val S hs
  have := hminor (S \ W)
  linarith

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

theorem solution (n m : ℕ) (hn : 0 < n) (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, DSICHardRev.IsXOS (v i)) (U₁ U₂ : Finset (Fin n)) (W₁ W₂ : Finset (Fin m))
    (hU : IsPartition2 U₁ U₂) (hW : IsPartition2 W₁ W₂) (hc : U₁.card = W₁.card)
    (hm : ∃ Mt, IsPerfectMatchingBetween (fun (i : Fin n) (e : Fin m) => (2751/10000 : ℝ) * AnyPriceShare.Bidding.anyPriceDual (1/(n:ℝ)) (v i) univ ≤ v i {e}) U₁ W₁ Mt ∧ IsMaximalMatching (fun (i : Fin n) (e : Fin m) => (2751/10000 : ℝ) * AnyPriceShare.Bidding.anyPriceDual (1/(n:ℝ)) (v i) univ ≤ v i {e}) Mt)
    (hdeg : ∀ i ∈ U₂, ((univ.filter ((fun (i : Fin n) (e : Fin m) => (2751/10000 : ℝ) * AnyPriceShare.Bidding.anyPriceDual (1/(n:ℝ)) (v i) univ ≤ v i {e}) i)).card : ℝ) ≤ n-3*(U₂.card : ℝ)) :
    ∃ P : Fin m → Fin n, ∀ i, (2751/10000 : ℝ) * AnyPriceShare.Bidding.anyPriceDual (1/(n:ℝ)) (v i) univ ≤ v i (AnyPriceShare.Bidding.allocBundle P i) := by
  classical
  let z (i : Fin n) := anyPriceDual (1/(n:ℝ)) (v i) univ
  let t (i : Fin n) := (1-a)*z i
  have ncard : U₁.card + U₂.card = n := by rw [← card_union_of_disjoint hU.1,hU.2,card_univ,Fintype.card_fin]
  have wc : (W₁.card : ℝ) = n-(U₂.card : ℝ) := by
    apply eq_sub_of_add_eq
    exact_mod_cast (by omega : W₁.card + U₂.card=n)
  have pick (i : Fin n) (hi : i∈U₂) (ht : 0<t i) (p : Fin m → ℝ) (hp : ∀ e,0≤p e)
      (b : (∑ e,p e) ≤ U₂.card + ∑ _e : Fin m,(0:ℝ)) :
      ∃ B ⊆ univ \ W₁,t i ≤ v i B ∧ (∑ e∈B,p e) ≤ 1/2 := by
    have hz : 0<z i := (mul_pos_iff_of_pos_left (by norm_num [a]:0<1-a)).mp ht
    obtain ⟨w,hw,hp',hs,hl⟩ := attain (n:=n) (v i)
    exact affordable hn _ (card_pos.mpr ⟨_,hi⟩) W₁ wc _ (hv i) _ hz (hdeg _ hi) w hw hp' hs hl p hp (by simpa using b)
  obtain ⟨Q,hin,hsep,hval,_⟩ := welfare U₂ (univ \ W₁) v hv t (fun _ => 0) (fun _ => le_rfl) pick
  obtain ⟨M,hm,_⟩ := hm
  have ub {i} (hi : i ∉ U₁) : i ∈ U₂ := by
    have : i ∈ U₁∪U₂ := hU.2 ▸ mem_univ i
    exact (mem_union.mp this).resolve_left hi
  apply finish_matching hn v (fun i => (xmono (hv i)).1) (fun i => a*z i) U₁ W₁ M hm Q
  · intro i hi
    exact disjoint_left.mpr fun e he hQ => (mem_sdiff.mp (hin _ (ub hi) hQ)).2 he
  · exact fun i hi j hj => hsep _ (ub hi) _ (ub hj)
  · intro i hi
    have h := hval _ (ub hi)
    by_cases hz : 0 ≤ z i
    · exact (show a*z i ≤ t i/2 by dsimp [t,a]; linarith).trans h
    · have h' := (xmono (hv i)).1 (empty_subset (Q i))
      rw [(xmono (hv i)).2] at h'
      exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num [a]) (le_of_not_ge hz)).trans h'
