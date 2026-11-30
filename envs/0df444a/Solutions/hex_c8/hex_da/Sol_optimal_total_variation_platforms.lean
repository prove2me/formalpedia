-- Prove2me | solution 1 for optimal_total_variation_platforms
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:32:06.377668+00:00
-- url     : https://prove2.me/submissions/5be765ec-aaa0-4edc-a215-b77ee7a481eb

import Definitions.hex_da.hex_03.Def_B66P0503
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open PlatformVariation
private theorem parity {n : ℕ} (b : Fin n → Bool) (t : ℕ) : turns b t%2=(before false b t).toNat := by
  induction t with
  | zero => simp [turns,before]
  | succ t ih =>
    have E : before false b (t+1)=atPos false b t := by simp [before]
    rw [turns,Finset.sum_range_succ,←turns,E,changeAt]
    cases h : before false b t <;> cases z : atPos false b t <;> simp [h,z] at * <;> omega
private theorem evenTurns {n : ℕ} (b : Fin n → Bool) : turns b (n+1)=2*runs b := by
  have h := parity b (n+1); simp [before,atPos] at h
  unfold runs; omega
private theorem findCut {n : ℕ} (A B : Fin n → Bool) (t : ℕ) (h : turns A t+2≤turns B t) :
    ∃ j≤t,turns B j=turns A j+2 := by
  induction t with
  | zero => simp [turns] at h
  | succ t ih =>
    by_cases g : turns A t+2≤turns B t
    · obtain ⟨j,hj,e⟩ := ih g; exact ⟨j,by omega,e⟩
    · have ab (b : Fin n → Bool) : turns b (t+1)=turns b t+changeAt b t := Finset.sum_range_succ _ _
      have step (b : Fin n → Bool) : changeAt b t≤1 := by unfold changeAt; split <;> omega
      rw [ab,ab] at h
      exact ⟨t+1,le_rfl,by rw [ab,ab]; have := step B; omega⟩
private def blend {n : ℕ} {T : Type} (A B : Fin n → T) (t : ℕ) : Fin n → T := fun i => if i.val<t then B i else A i
private theorem blendAt {n : ℕ} {T : Type} (z : T) (A B : Fin n → T) (t i : ℕ) : atPos z (blend A B t) i=(if i<t then atPos z B i else atPos z A i) := by
  unfold atPos; split <;> simp_all [blend]
private theorem blendTurn {n : ℕ} (A B : Fin n → Bool) (t : ℕ) (h : before false A t=before false B t) (i : ℕ) :
    changeAt (blend A B t) i=if i<t then changeAt B i else changeAt A i := by
  unfold changeAt; rw [blendAt]
  by_cases lt : i<t
  · rw [if_pos lt,if_pos lt]; unfold before; by_cases z : i=0 <;> simp [z,blendAt,show i-1<t by omega]
  · rw [if_neg lt,if_neg lt]; by_cases e : i=t
    · subst i; congr 1; unfold before at h ⊢; by_cases z : t=0 <;> simp [z,blendAt] at *; split <;> simp_all
    · unfold before; by_cases z : i=0 <;> simp [z,blendAt,show ¬i-1<t by omega]
private theorem blendP {n : ℕ} (A B : Fin n → Bool) (t N : ℕ) (h : before false A t=before false B t) (ht : t≤N) :
    turns (blend A B t) N + turns A t = turns A N + turns B t := by
  induction N with
  | zero => simp_all [turns]
  | succ N ih =>
    by_cases e : t=N+1
    · subst t; have g : turns (blend A B (N+1)) (N+1)=turns B (N+1) := by
        unfold turns; apply Finset.sum_congr rfl; intro i hi; simp [blendTurn A B _ h,Finset.mem_range.mp hi]
      omega
    · have p := ih (by omega); have AB (b : Fin n → Bool) : turns b (N+1)=turns b N+changeAt b N := Finset.sum_range_succ _ _
      rw [AB,AB,blendTurn A B t h,if_neg (by omega)]
      omega
private theorem balances {n k : ℕ} (w : Fin n → ℝ) (A B : Fin n → Bool) (hA : runs A≤k) (hB : runs B≤k+2) :
    ∃ X Y, runs X≤k+1 ∧ runs Y≤k+1 ∧ score w (bits X)+score w (bits Y)=score w (bits A)+score w (bits B) := by
  by_cases h : runs B≤k+1
  · exact ⟨A,B,by omega,h,rfl⟩
  have eA := evenTurns A; have eB := evenTurns B
  obtain ⟨t,ht,e⟩ := findCut A B (n+1) (by omega)
  have eq : before false A t=before false B t := by
    have pa := parity A t; have pb := parity B t; rw [e] at pb
    cases l : before false A t <;> cases r : before false B t <;> simp [l,r] at * <;> omega
  let X := blend A B t; let Y := blend B A t
  have ep := blendP A B t (n+1) eq ht; have eq' := blendP B A t (n+1) eq.symm ht
  have rx := evenTurns X; have ry := evenTurns Y
  change turns X _+_=_ at ep
  change turns Y _+_=_ at eq'
  refine ⟨X,Y,by omega,by omega,?_⟩
  unfold score; rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
  by_cases t' : i.val<t <;> simp [X,Y,blend,bits,t',add_comm]
private theorem attains {n : ℕ} (w : Fin n → ℝ) (k : ℕ) :
    (∃ b, runs b≤k ∧ score w (bits b)=best w k) ∧ ∀ b,runs b≤k → score w (bits b)≤best w k := by
  classical
  let F := ((Finset.univ.filter (fun b : Fin n → Bool => runs b≤k)).image (fun b => score w (bits b)))
  have has : best w k∈F := Finset.max'_mem _ _
  obtain ⟨b,hb,e⟩ := Finset.mem_image.mp has
  exact ⟨⟨b,(Finset.mem_filter.mp hb).2,e⟩,fun x hx => Finset.le_max' F _ (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩)⟩
private theorem discrete {n : ℕ} (w : Fin n → ℝ) (k : ℕ) : best w k+best w (k+2)≤2*best w (k+1) := by
  obtain ⟨A,ha,ea⟩ := (attains w k).1; obtain ⟨B,hb,eb⟩ := (attains w (k+2)).1
  obtain ⟨X,Y,hx,hy,eq⟩ := balances w A B ha hb
  linarith [(attains w (k+1)).2 X hx,(attains w (k+1)).2 Y hy]
private theorem slope {n : ℕ} (w : Fin n → ℝ) (k j : ℕ) :
    best w j ≤ best w k + (j-k : ℝ)*(best w (k+1)-best w k) := by
  have fall (l r : ℕ) (h : l≤r) : best w (r+1)-best w r≤best w (l+1)-best w l := by
    induction h with
    | refl => rfl
    | @step r h ih => linarith [discrete w r]
  rcases le_total k j with le|le
  · induction le with
    | refl => simp
    | @step j le ih => have h := fall k j le; push_cast; linarith
  · obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le le
    have down (m : ℕ) : best w j ≤ best w (j+m) - (m:ℝ)*(best w (j+m+1)-best w (j+m)) := by
      induction m with
      | zero => simp
      | succ m ih =>
        have E : j+(m+1)=j+m+1 := by omega
        have hd := fall (j+m) (j+(m+1)) (by omega)
        rw [E] at hd ⊢
        have H := mul_le_mul_of_nonneg_left hd (by positivity : 0≤(m:ℝ))
        push_cast; linarith
    subst k; convert down m using 1 <;> push_cast <;> ring
private theorem bitsVar {n : ℕ} (b : Fin n → Bool) : variation (bits b)=2*(runs b:ℝ) := by
  unfold variation
  have h := congrArg (fun x : ℕ => (x:ℝ)) (evenTurns b)
  simp only [turns,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum] at h
  rw [←h]
  apply Finset.sum_congr rfl; intro i _
  have a (j : ℕ) : atPos 0 (bits b) j=(if atPos false b j then 1 else 0) := by unfold atPos; split <;> simp [bits]
  have p : before 0 (bits b) i=(if before false b i then 1 else 0) := by by_cases z : i=0 <;> simp [before,z,a]
  rw [a,p,changeAt]
  cases atPos false b i <;> cases before false b i <;> simp
private theorem scoreMix {n : ℕ} (w x y : Fin n → ℝ) (r s : ℝ) :
    score w (fun i => r*x i+s*y i)=r*score w x+s*score w y := by
  unfold score; rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
private theorem atMix {n : ℕ} (x y : Fin n → ℝ) (r s : ℝ) (i : ℕ) :
    atPos 0 (fun j => r*x j+s*y j) i=r*atPos 0 x i+s*atPos 0 y i := by unfold atPos; split <;> simp
private theorem beforeMix {n : ℕ} (x y : Fin n → ℝ) (r s : ℝ) (i : ℕ) :
    before 0 (fun j => r*x j+s*y j) i=r*before 0 x i+s*before 0 y i := by by_cases h : i=0 <;> simp [before,h,atMix]
private theorem varMix {n : ℕ} (x y : Fin n → ℝ) (r s : ℝ) (hr : 0≤r) (hs : 0≤s) :
    variation (fun i => r*x i+s*y i)≤r*variation x+s*variation y := by
  unfold variation; rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro i _
  rw [atMix,beforeMix,show r*atPos 0 x i+s*atPos 0 y i-(r*before 0 x i+s*before 0 y i)=r*(atPos 0 x i-before 0 x i)+s*(atPos 0 y i-before 0 y i) by ring]
  simpa [abs_mul,abs_of_nonneg hr,abs_of_nonneg hs] using abs_add_le (r*(atPos 0 x i-before 0 x i)) (s*(atPos 0 y i-before 0 y i))
private theorem stripAbs (e a b : ℝ) (ha : 0≤a) (hb : 0≤b) (amin : 0<a → e≤a) (bmin : 0<b → e≤b) :
    |a-b| = e*|(if 0<a then (1:ℝ) else 0)-(if 0<b then 1 else 0)| +
      |(a-e*(if 0<a then 1 else 0))-(b-e*(if 0<b then 1 else 0))| := by
  by_cases p : 0<a <;> by_cases q : 0<b
  · have E : a-e-(b-e)=a-b := by ring
    simp [p,q,E]
  · have z : b=0 := by linarith
    simp [p,z,abs_of_nonneg ha,abs_of_nonneg (sub_nonneg.mpr (amin p))]
  · have z : a=0 := by linarith
    simp [q,z,abs_of_nonneg hb,abs_of_nonpos (sub_nonpos.mpr (bmin q))]
  · simp [p,q]
private theorem affineUpper {n : ℕ} (w : Fin n → ℝ) (c s : ℝ) (hc : 0≤c)
    (line : ∀ b : Fin n → Bool,score w (bits b)≤c+s*runs b)
    (x : Fin n → ℝ) (L : ℝ) (hL : 0≤L) (bounds : ∀ i,0≤x i ∧ x i≤L) :
    score w x≤L*c+s*(variation x/2) := by
  classical
  let P := Finset.univ.filter fun i : Fin n => 0<x i
  by_cases existsPos : P.Nonempty
  · obtain ⟨j,hj,min⟩ := Finset.exists_min_image P x existsPos
    let e := x j
    have ep : 0<e := (Finset.mem_filter.mp hj).2
    have eL : e≤L := (bounds j).2
    let b := fun i : Fin n => decide (0<x i)
    let y := fun i => x i-e*bits b i
    have lo (i : Fin n) (h : 0<x i) : e≤x i := min _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have yb (i : Fin n) : 0≤y i ∧ y i≤L-e := by
      by_cases h : 0<x i
      · simpa [y,b,bits,h] using And.intro (sub_nonneg.mpr (lo i h)) (sub_le_sub_right (bounds i).2 e)
      · have E : x i=0 := by have := (bounds i).1; linarith
        simp [y,b,bits,E,eL]
    have dec : (Finset.univ.filter (fun i => 0<y i)).card<P.card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
      · intro i hi; apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
        by_contra! q; have z : x i=0 := by have := (bounds i).1; linarith
        have yz : y i=0 := by simp [y,b,bits,z]
        have hp := (Finset.mem_filter.mp hi).2; linarith
      · intro eq; have hh := (Finset.mem_filter.mp (eq.symm ▸ hj)).2
        have yz : y j=0 := by simp [y,b,bits,show 0<x j from ep,e]
        linarith
    have vpart : variation x=e*variation (bits b)+variation y := by
      unfold variation; rw [Finset.mul_sum,←Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
      have loc (i : ℕ) : 0≤atPos 0 x i ∧ (0<atPos 0 x i → e≤atPos 0 x i) ∧
          atPos 0 (bits b) i=(if 0<atPos 0 x i then 1 else 0) ∧ atPos 0 y i = atPos 0 x i-e*atPos 0 (bits b) i := by
        unfold atPos; split
        · exact ⟨(bounds _).1,lo _,by simp [bits,b],rfl⟩
        · simp
      have prev (i : ℕ) : 0≤before 0 x i ∧ (0<before 0 x i → e≤before 0 x i) ∧
          before 0 (bits b) i=(if 0<before 0 x i then 1 else 0) ∧ before 0 y i=before 0 x i-e*before 0 (bits b) i := by
        by_cases h : i=0
        · simp [before,h]
        · simpa [before,h] using loc (i-1)
      obtain ⟨ha,am,ba,ya⟩ := loc i; obtain ⟨hb,bm,bb,yb⟩ := prev i
      rw [ya,yb,ba,bb]; exact stripAbs e _ _ ha hb am bm
    have sc : score w x=e*score w (bits b)+score w y := by
      have h := (scoreMix w (bits b) y e 1).symm
      simp only [one_mul] at h
      rw [h]; congr 1; funext i; dsimp [y]; ring
    have IH := affineUpper w c s hc line y (L-e) (sub_nonneg.mpr eL) yb
    have H := mul_le_mul_of_nonneg_left (line b) ep.le
    rw [vpart,bitsVar,sc]
    linarith
  · have zero : x=0 := by
      funext i; by_contra ne
      have h : 0<x i := lt_of_le_of_ne (bounds i).1 (Ne.symm ne)
      exact existsPos ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    rw [zero]; have vx : variation (0 : Fin n → ℝ)=0 := by unfold variation; apply Finset.sum_eq_zero; intro i _; simp [atPos,before]
    simp [score,vx,mul_nonneg hL hc]
termination_by (Finset.univ.filter (fun i => 0<x i)).card
decreasing_by exact dec
theorem solution {n : ℕ} (w : Fin n → ℝ) :
    (∀ k, PlatformVariation.best w k+PlatformVariation.best w (k+2)≤2*PlatformVariation.best w (k+1)) ∧
    (∀ (k : ℕ) (t : ℝ), 0≤t → t≤1 →
      IsGreatest {z : ℝ | ∃ x, PlatformVariation.feasible x ((k:ℝ)+t) ∧ z=PlatformVariation.score w x}
        ((1-t)*PlatformVariation.best w k+t*PlatformVariation.best w (k+1))) := by
  classical
  refine ⟨discrete w,?_⟩; intro k t ht he
  obtain ⟨a,ak,av⟩ := (attains w k).1
  obtain ⟨b,bk,bv⟩ := (attains w (k+1)).1
  refine ⟨?_,?_⟩
  · let mix := fun i => (1-t)*bits a i + t*bits b i
    have h0 : 0≤1-t := sub_nonneg.mpr he
    refine ⟨mix,⟨?_,?_⟩,?_⟩
    · intro i; cases ha : a i <;> cases hb : b i <;> simp [mix,bits,ha,hb,ht,he,h0] <;> linarith
    · have h := varMix (bits a) (bits b) (1-t) t h0 ht
      rw [bitsVar,bitsVar] at h
      have x := mul_le_mul_of_nonneg_left (show (runs a:ℝ)≤k by exact_mod_cast ak) h0
      have y := mul_le_mul_of_nonneg_left (show (runs b:ℝ)≤(k:ℝ)+1 by exact_mod_cast bk) ht
      dsimp [mix]; linarith
    · dsimp [mix]; rw [scoreMix,av,bv]
  · rintro _ ⟨x,⟨bounds,V⟩,rfl⟩
    let s := best w (k+1)-best w k; let c := best w k-(k:ℝ)*s
    have hs : 0≤s := sub_nonneg.mpr (av ▸ (attains w (k+1)).2 a (Nat.le_succ_of_le ak))
    have c0 : 0≤c := by
      have z := slope w k 0
      have H : runs (fun _ : Fin n => false)=0 := by
        unfold runs turns; have e (i : ℕ) : changeAt (fun _ : Fin n => false) i=0 := by unfold changeAt before atPos; split <;> simp
        simp [e]
      have B : 0≤best w 0 := by simpa [score,bits] using (attains w 0).2 (fun _ => false) H.le
      dsimp [c,s]; push_cast at z; linarith
    have l (b : Fin n → Bool) : score w (bits b)≤c+s*runs b := by
      have d := slope w k (runs b)
      have h := (attains w (runs b)).2 b le_rfl
      dsimp [c,s]; linarith
    have H := affineUpper w c s c0 l x 1 zero_le_one bounds
    have le := mul_le_mul_of_nonneg_left (show variation x/2≤(k:ℝ)+t by linarith) hs
    dsimp [c,s] at H le; linarith
