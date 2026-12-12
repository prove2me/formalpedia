-- Prove2me | solution 1 for P06JumpCutTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T19:32:53.373907+00:00
-- url     : https://prove2.me/submissions/6f402d8a-20c2-45e9-a5ab-af35cdb346e4

import Definitions.hex_52.hex_36.Def_P06JumpCut
import Mathlib.Tactic.Tauto

namespace P06JumpCut.Board
variable {B : Board} {J : Jumps} {u v x y z p q : ℕ}

private theorem ends (B : Board) : B.a < B.b := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by have := B.many;omega : 0 < B.I.card)
  exact (B.inner x hx).1.trans (B.inner x hx).2

private theorem bounds (h : B.cut u) : B.a ≤ u ∧ u ≤ B.b := by
  have := ends B
  rcases h with e|e|e
  · omega
  · omega
  · have := B.inner u e;omega

private theorem rm (u : ℕ) (h : B.cut u) : 0 < u ∧ u < B.n := by
  have := bounds h;have := B.left;have := B.right;omega

private theorem adv (hj : B.legal J) (e : B.edge J x y) : x<y ∧ y≤x+3 ∧ y≤B.n := by
  rcases e with ⟨l,e|e⟩
  · omega
  · have := hj x y e;omega

private theorem alive (a : B.R J x) : ¬B.cut x := by cases a <;> assumption
private theorem alive' (a : B.To J x) : ¬B.cut x := by cases a <;> assumption

private theorem disj (hm : B.Minimal J) (r : B.R J x) (t : B.To J x) : False := by
  induction t with
  | stop => exact hm.1 r
  | step e t _ ih => exact ih (.step r e (alive' t))

private theorem restore (h : B.R J x) (e : B.edge J x u) (f : B.edge J u y) (t : B.To J y) :
    B.From J (fun z => B.cut z ∧ z≠u) B.n := by
  have lift : B.From J (fun z => B.cut z ∧ z≠u) x := by
    clear e
    induction h with
    | start ok => exact .start (fun d => ok d.1)
    | step _ g ok ih => exact .step ih g (fun d => ok d.1)
  have ty := From.step (From.step lift e (by simp)) f (fun d => alive' t d.1)
  clear f
  induction t with
  | stop => exact ty
  | step e t _ ih => exact ih (.step ty e (fun d => alive' t d.1))

private theorem incoming (_hj : B.legal J) (hm : B.Minimal J) (hu : B.cut u) :
    ∃ a, B.R J a ∧ B.edge J a u := by
  have step {w} (h : B.From J (fun z => B.cut z ∧ z≠u) w) :
      B.R J w ∨ ∃ a, B.R J a ∧ B.edge J a u := by
    induction h with
    | start => exact Or.inl (.start (fun h => (Nat.lt_irrefl 0) (rm 0 h).1))
    | @step x y _ e ok ih =>
      rcases ih with r|r
      · by_cases a : y=u
        · subst y;exact Or.inr ⟨x,r,e⟩
        · exact Or.inl (.step r e (fun h => ok ⟨h,a⟩))
      · exact Or.inr r
  exact (step (hm.2 u hu)).resolve_left hm.1

private theorem outgoing (_hj : B.legal J) (hm : B.Minimal J) (hu : B.cut u) :
    ∃ b, B.edge J u b ∧ B.To J b := by
  have step {w} (h : B.From J (fun z => B.cut z ∧ z≠u) w) (t : B.To J w) :
      ∃ b, B.edge J u b ∧ B.To J b := by
    induction h with
    | start => exact False.elim (disj hm (.start (alive' t)) t)
    | @step x y hx e _ ih =>
      by_cases a : x=u
      · subst x;exact ⟨y,e,t⟩
      have nx : ¬B.cut x := by cases hx <;> grind
      exact ih (.step e t nx)
  exact step (hm.2 u hu) (.stop (fun h => (Nat.lt_irrefl _) (rm _ h).2))

private theorem crossR (hj : B.legal J) (hm : B.Minimal J) (hu : B.cut u) (ub : u < B.b) :
    ∃ x y, B.R J x ∧ x<u ∧ u<y ∧ J x y ∧ (B.R J y ∨ y=B.b) := by
  obtain ⟨a,ra,e⟩ := incoming hj hm (u:=B.b) (Or.inr (Or.inl rfl))
  have claim {a b} (r : B.R J a) (e : B.edge J a b) (hb : u<b) (tag : B.R J b ∨ b=B.b) :
      ∃ x y, B.R J x ∧ x<u ∧ u<y ∧ J x y ∧ (B.R J y ∨ y=B.b) := by
    induction r generalizing b with
    | start ok =>
      have := (rm u hu).1
      exact ⟨0,b,.start ok,this,hb,e.2.resolve_left (by omega),tag⟩
    | @step x y r f ok ih =>
      by_cases yu : y<u
      · exact ⟨y,b,.step r f ok,yu,hb,e.2.resolve_left (by omega),tag⟩
      · have ne : y≠u := fun h => ok (h.symm ▸ hu)
        exact ih f (by omega) (Or.inl (.step r f ok))
  exact claim ra e ub (Or.inr rfl)

private theorem crossC (hj : B.legal J) (hm : B.Minimal J) (hu : B.cut u) (au : B.a < u) :
    ∃ x y, B.To J y ∧ x<u ∧ u<y ∧ J x y ∧ (B.To J x ∨ x=B.a) := by
  obtain ⟨b,e,t⟩ := outgoing hj hm (u:=B.a) (Or.inl rfl)
  have claim {a b} (t : B.To J b) (e : B.edge J a b) (ha : a<u) (tag : B.To J a ∨ a=B.a) :
      ∃ x y, B.To J y ∧ x<u ∧ u<y ∧ J x y ∧ (B.To J x ∨ x=B.a) := by
    induction t generalizing a with
    | stop ok =>
      have := (rm u hu).2
      exact ⟨a,B.n,.stop ok,ha,this,e.2.resolve_left (by omega),tag⟩
    | @step x y f t ok ih =>
      by_cases ux : u<x
      · exact ⟨a,x,.step f t ok,ha,ux,e.2.resolve_left (by omega),tag⟩
      · have ne : x≠u := fun h => ok (h.symm ▸ hu)
        exact ih f (by omega) (Or.inl (.step f t ok))
  exact claim t e au (Or.inr rfl)

private theorem smallgap (hj : B.legal J) (hm : B.Minimal J) (hu : B.cut u) (hv : B.cut v)
    (h : u+3<v) : ∃ t, B.cut t ∧ u<t ∧ t<v := by
  have := bounds hv;have := bounds hu
  obtain ⟨x,y,_,xy,uy,j,ry⟩ := crossR hj hm hu (by omega)
  obtain ⟨z,w,_,zv,vw,k,tz⟩ := crossC hj hm hv (by omega)
  have := hj x y j; have hn := hj z w k
  have r := ry.resolve_right (by omega)
  have t := tz.resolve_right (by omega)
  by_contra! gap
  have prop : ∀ i, y≤i → i≤z → B.R J i := by
    intro i hy hi
    induction i,hy using Nat.le_induction with
    | base => exact r
    | succ i _ ih =>
      exact .step (ih (by omega)) ⟨by omega,Or.inl rfl⟩ (fun h => (gap _ h (by omega)).not_gt (by omega))
  exact disj hm (prop z (by omega) le_rfl) t

private theorem bad_of (a b : ℕ) (h : x ≤ B.n) (ne : a≠b) (inE : J a x) (outE : J x b) :
    x ∈ B.bad J := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),a,b,ne,Or.inr inE,Or.inl outE⟩

private theorem local_pair (hj : B.legal J) (hm : B.Minimal J) (hu : u ∈ B.I) :
    B.R J (u-1) ∧ B.To J (u+1) ∧ u-1 ∈ B.bad J ∧ u+1 ∈ B.bad J := by
  obtain ⟨au,ub⟩ := B.inner _ hu
  have cu : B.cut u := Or.inr (Or.inr hu)
  obtain ⟨x,y,rx,xu,uy,hxy,ry⟩ := crossR hj hm cu ub
  obtain ⟨z,w,tw,zu,uw,hzw,tz⟩ := crossC hj hm cu au
  have hx := hj x y hxy
  have hz := hj z w hzw
  have nx : x≠z := by
    rintro rfl
    exact tz.elim (disj hm rx) (fun h => alive rx (Or.inl h))
  have ny : y≠w := by
    rintro rfl
    exact ry.elim (fun r => disj hm r tw) (fun h => alive' tw (Or.inr (Or.inl h)))
  have lr := B.left;have right := B.right
  have good : x=u-1 := by
    by_contra neg
    have za : z=B.a := tz.resolve_left (fun t => disj hm (.step rx ⟨by omega,Or.inl (by omega)⟩ (alive' t)) t)
    have yb : y=B.b := ry.resolve_left (fun r => disj hm r (.step ⟨by omega,Or.inl (by omega)⟩ tw (alive r)))
    have sub : B.I ⊆ {u} := by intro i hi;have := B.inner i hi;exact Finset.mem_singleton.mpr (by omega)
    have := Finset.card_le_card sub;rw [Finset.card_singleton] at this;have := B.many;omega
  have rightone : w=u+1 := by omega
  have zn : ¬ B.R J z := fun r => tz.elim (disj hm r) (fun h => alive r (Or.inl h))
  have yn : ¬ B.To J y := fun t => ry.elim (fun r => disj hm r t) (fun h => alive' t (Or.inr (Or.inl h)))
  rw [← good,← rightone]
  refine ⟨rx,tw,?_,?_⟩
  · cases rx with
    | start => omega
    | @step a x ra e ok =>
      have h := adv hj e
      have j := e.2.resolve_left (fun l => zn ((show a=z by omega) ▸ ra))
      exact bad_of a y (by omega) (by omega) j hxy
  · cases tw with
    | stop => omega
    | @step w b e tb _ =>
      have h := adv hj e
      have j := e.2.resolve_left (fun l => yn ((show b=y by omega) ▸ tb))
      exact bad_of z b (by omega) (by omega) hzw j

private def near (B : Board) := (B.I.image fun u => u-1) ∪ (B.I.image fun u => u+1)

private theorem necessity (hj : B.legal J) (hm : B.Minimal J) :
    B.Shape ∧ near B ⊆ B.bad J := by
  have loc := fun u hu => local_pair hj hm (u:=u) hu
  refine ⟨⟨?_,?_,fun _ _ hu hv h => smallgap hj hm hu hv h⟩,?_⟩
  · intro u hu
    obtain ⟨r,t,_⟩ := loc u hu
    have := B.inner u hu
    have x : u-1≠B.a := fun h => alive r (Or.inl h)
    have y : u+1≠B.b := fun h => alive' t (Or.inr (Or.inl h))
    omega
  · intro u hu v hv h
    have r := (loc v hv).1
    have t := (loc u hu).2.1
    have x : v-1≠u := fun e => alive r (Or.inr (Or.inr (e.symm ▸ hu)))
    have y : v-1≠u+1 := fun e => disj hm (e ▸ r) t
    omega
  intro z hz
  rcases Finset.mem_union.mp hz with l|r
  · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp l;exact (loc _ hu).2.2.1
  · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp r;exact (loc _ hu).2.2.2

private theorem sep (hs : B.Shape) (hu : u∈B.I) (hv : v∈B.I) : u=v ∨ u+3≤v ∨ v+3≤u := by
  rcases lt_trichotomy u v with e|e|e
  · exact Or.inr (Or.inl (hs.2.1 _ hu _ hv e))
  · exact Or.inl e
  · exact Or.inr (Or.inr (hs.2.1 _ hv _ hu e))

private theorem count_near (hs : B.Shape) : (near B).card = 2*B.I.card := by
  have di : Disjoint (B.I.image (fun u => u-1)) (B.I.image (fun u => u+1)) := by
    apply Finset.disjoint_left.mpr
    intro z hz uz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨v,hv,e⟩ := Finset.mem_image.mp uz
    have := sep hs hu hv;omega
  rw [near,Finset.card_union_of_disjoint di,Finset.card_image_of_injOn,Finset.card_image_of_injOn,Nat.two_mul]
  · intro i _ j _ h;dsimp at h;omega
  · intro i hi j hj h;dsimp at h;have := B.inner _ hi;have := B.inner _ hj;omega

private structure Frame (B : Board) (p q : ℕ) : Prop where
  sh : B.Shape
  p0 : p ∈ B.I
  q0 : q ∈ B.I
  bounds : ∀ u ∈ B.I, p ≤ u ∧ u ≤ q
  l : B.a+2 ≤ p ∧ p ≤ B.a+3
  r : q+2 ≤ B.b ∧ B.b ≤ q+3

private theorem frame (hs : B.Shape) : ∃ p q, Frame B p q := by
  have ne := Finset.card_pos.mp (by have := B.many;omega : 0 < B.I.card)
  let p := B.I.min' ne
  let q := B.I.max' ne
  have hp : p ∈ B.I := Finset.min'_mem _ _
  have hq : q ∈ B.I := Finset.max'_mem _ _
  have bb : ∀ u∈B.I, p≤u ∧ u≤q := fun i hi => ⟨Finset.min'_le _ _ hi,Finset.le_max' _ _ hi⟩
  refine ⟨p,q,hs,hp,hq,bb,⟨(hs.1 _ hp).1,?_⟩,⟨(hs.1 _ hq).2,?_⟩⟩
  · by_contra! he
    obtain ⟨t,ht,at',tp⟩ := hs.2.2 _ _ (Or.inl rfl) (Or.inr (Or.inr hp)) he
    have := B.inner _ hp
    rcases ht with h|h|h <;> first | omega | have := bb _ h;omega
  · by_contra! he
    obtain ⟨t,ht,qt,tb⟩ := hs.2.2 _ _ (Or.inr (Or.inr hq)) (Or.inr (Or.inl rfl)) he
    have := B.inner _ hq
    rcases ht with h|h|h <;> first | omega | have := bb _ h;omega

private theorem prev (f : Frame B p q) (hu : u∈B.I) (ne : u≠p) : u-3∈B.I := by
  have := f.bounds _ hu
  have e := f.sh.2.1 _ f.p0 _ hu (by omega)
  let s := B.I.filter (·<u)
  have sn : s.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨f.p0,by omega⟩⟩
  let v := s.max' sn
  obtain ⟨hv,vu⟩ := Finset.mem_filter.mp (show v∈s from Finset.max'_mem _ _)
  have h := f.sh.2.1 _ hv _ hu vu
  by_cases e : v+3=u
  · rwa [show u-3=v by omega]
  obtain ⟨w,hw,vw,wu⟩ := f.sh.2.2 _ _ (Or.inr (Or.inr hv)) (Or.inr (Or.inr hu)) (by omega)
  have := B.inner _ hv;have := B.inner _ hu
  rcases hw with h|h|h
  · omega
  · omega
  · have : w≤v := Finset.le_max' _ _ (show w ∈ s from Finset.mem_filter.mpr ⟨h,wu⟩);omega

private theorem next_inner (f : Frame B p q) (hu : u∈B.I) (ne : u≠q) : u+3∈B.I := by
  have := f.bounds _ hu
  let s := B.I.filter (u<·)
  have sn : s.Nonempty := ⟨q,Finset.mem_filter.mpr ⟨f.q0,by omega⟩⟩
  let v := s.min' sn
  obtain ⟨hv,uv⟩ := Finset.mem_filter.mp (show v∈s from Finset.min'_mem _ _)
  have h := f.sh.2.1 _ hu _ hv uv
  by_cases e : u+3=v
  · rwa [e]
  obtain ⟨w,hw,uw,wv⟩ := f.sh.2.2 _ _ (Or.inr (Or.inr hu)) (Or.inr (Or.inr hv)) (by omega)
  have := B.inner _ hv;have := B.inner _ hu
  rcases hw with h|h|h
  · omega
  · omega
  · have : v≤w := Finset.min'_le _ _ (show w∈s from Finset.mem_filter.mpr ⟨h,uw⟩);omega

private theorem legal_rails (f : Frame B p q) : B.legal (B.rails p q) := by
  have := B.left; have := B.right; have := f.l;have := f.r;have := B.inner _ f.p0
  intro x y h
  rcases h with ⟨e,g⟩|⟨e,g⟩|⟨u,hu,⟨e,g⟩|⟨e,g⟩⟩
  · omega
  · omega
  · have := f.sh.1 _ hu;omega
  · have := f.sh.1 _ hu;omega

private theorem rail_bound (f : Frame B p q) : B.bad (B.rails p q) ⊆ near B := by
  classical
  intro z hz
  obtain ⟨_,x,y,ne,hx,hy⟩ := Finset.mem_filter.mp hz
  by_contra no
  have ext (w : ℕ) (h : Adj (B.rails p q) z w) :
      (z=B.a-1 ∧ w=p-1) ∨ (z=B.b+1 ∧ w=q+1) ∨ (z=q+2 ∧ w=q-1) ∨ (z=p-2 ∧ w=p+1) := by
    have nl (i : ℕ) (hi : i ∈ B.I) (e : i-1=z) : False :=
      no (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,hi,e⟩))
    have nr (i : ℕ) (hi : i ∈ B.I) (e : i+1=z) : False :=
      no (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,hi,e⟩))
    rcases h with (h|h|⟨i,hi,h|h⟩)|(h|h|⟨i,hi,h|h⟩)
    · exact Or.inl h
    · exact False.elim (nr _ f.q0 h.1.symm)
    · exact False.elim (nl _ hi h.1.symm)
    · have e : i=p := by
        by_contra ne
        have := f.l;have := f.bounds _ hi;have := f.sh.2.1 _ f.p0 _ hi (by omega)
        exact nr _ (prev f hi ne) (by omega)
      omega
    · exact False.elim (nl _ f.p0 h.2.symm)
    · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
    · have e : i=q := by
        by_contra ne
        exact nl _ (next_inner f hi ne) (by omega)
      omega
    · exact False.elim (nr _ hi h.2.symm)
  have := ext x hx;have := ext y hy;have := f.l;have := f.r
  have := f.bounds p f.p0;have := B.left;omega

private theorem safeL (hs : B.Shape) (hu : u∈B.I) : ¬B.cut (u-1) := by
  have := hs.1 _ hu
  intro h;rcases h with e|e|e
  · omega
  · omega
  · have := sep hs hu e;omega
private theorem safeR (hs : B.Shape) (hu : u∈B.I) : ¬B.cut (u+1) := by
  have := hs.1 _ hu
  intro h;rcases h with e|e|e
  · omega
  · omega
  · have := sep hs hu e;omega

private theorem rail_cut (f : Frame B p q) : ¬B.R (B.rails p q) B.n := by
  let left := fun z => z<B.a ∨ (∃ i ∈ B.I,z=i-1) ∨ (z=B.b-1 ∧ q+3=B.b)
  have bound (z : ℕ) (rz : B.R (B.rails p q) z) : left z := by
    induction rz with
    | start => exact Or.inl B.left
    | @step x y rx e ok ih =>
      have na : y≠B.a := fun h => ok (Or.inl h)
      have nb : y≠B.b := fun h => ok (Or.inr (Or.inl h))
      have ny : y∉B.I := fun h => ok (Or.inr (Or.inr h))
      have cnot (i : ℕ) (hi : i ∈ B.I) : x≠i-2 := by
        have := f.sh.1 _ hi
        rcases ih with h|⟨u,hu,h⟩|h
        · omega
        · have := sep f.sh hu hi;omega
        · omega
      rcases e.2 with h|(h|h|⟨i,hi,h|h⟩)
      · rcases ih with lt|⟨i,hi,xi⟩|xb
        · exact Or.inl (by omega)
        · exact False.elim (ny ((show i=y by have := B.inner _ hi;omega) ▸ hi))
        · omega
      · exact Or.inr (Or.inl ⟨p,f.p0,h.2⟩)
      · have := f.r
        rcases ih with lt|⟨i,hi,xi⟩|xb
        · have := B.inner _ f.q0;omega
        · have := f.bounds _ hi;omega
        · omega
      · by_cases he : i=q
        · have := f.r;exact Or.inr (Or.inr (by omega))
        · exact Or.inr (Or.inl ⟨i+3,next_inner f hi he,by omega⟩)
      · exact False.elim (cnot _ hi h.1)
  intro r
  have := B.right;have := ends B
  rcases bound _ r with h|⟨i,hi,h⟩|h
  · omega
  · have := B.inner _ hi;omega
  · omega

private theorem rail_min (f : Frame B p q) : B.Minimal (B.rails p q) := by
  have ba := B.left;have endb := B.right;have ab := ends B;have lp := f.l;have rq := f.r
  have first : B.R (B.rails p q) (B.a-1) := by
    suffices ∀ x, x<B.a → B.R (B.rails p q) x from this _ (by omega)
    intro x hx
    have ok : ¬ B.cut x := fun h => by have := bounds h;omega
    induction x with
    | zero => exact .start ok
    | succ x ih =>
      exact .step (ih (by omega) (fun h => by have := bounds h;omega)) ⟨by omega,Or.inl rfl⟩ ok
  have last : B.To (B.rails p q) (B.b+1) := by
    suffices ∀ d x, B.n-x=d → B.b<x → x≤B.n → B.To (B.rails p q) x from this _ _ rfl (by omega) endb
    intro d
    induction d with
    | zero =>
      intro x h l r
      rw [show x=B.n by omega]
      exact .stop (fun h => by have := bounds h;omega)
    | succ d ih =>
      intro x h l r
      exact .step ⟨by omega,Or.inl rfl⟩ (ih (x+1) (by omega) (by omega) (by omega))
        (fun h => by have := bounds h;omega)
  have reach (i : ℕ) (hi : i ∈ B.I) : B.R (B.rails p q) (i-1) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have := f.sh.1 _ hi
      by_cases e : i=p
      · subst i;exact .step first ⟨by omega,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩ (safeL f.sh hi)
      have g := prev f hi e
      have u := ih (i-3) (by omega) g
      have := B.inner _ g
      exact .step u ⟨by omega,Or.inr (Or.inr (Or.inr ⟨_,g,Or.inl ⟨rfl,by omega⟩⟩))⟩ (safeL f.sh hi)
  have finish (i : ℕ) (hi : i ∈ B.I) : B.To (B.rails p q) (i+1) := by
    induction eq : q-i using Nat.strong_induction_on generalizing i with
    | h d ih =>
      have := f.bounds _ hi
      by_cases e : i=q
      · subst i;exact .step ⟨by omega,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩ last (safeR f.sh hi)
      have g := next_inner f hi e
      have u := ih (q-(i+3)) (by omega) (i+3) g rfl
      have := f.sh.1 _ g
      exact .step ⟨by omega,Or.inr (Or.inr (Or.inr ⟨_,g,Or.inr ⟨by omega,rfl⟩⟩))⟩ u (safeR f.sh hi)
  refine ⟨rail_cut f,?_⟩
  intro u hu
  rcases hu with e|e|hi
  · subst u
    have rp := finish _ f.p0
    have e : B.edge (B.rails p q) (B.a-1) B.a := ⟨by omega,Or.inl (by omega)⟩
    have := B.inner _ f.p0
    by_cases gap : p=B.a+2
    · exact restore first e ⟨by omega,Or.inr (Or.inr (Or.inr ⟨p,f.p0,Or.inr ⟨by omega,rfl⟩⟩))⟩ rp
    have ok : ¬B.cut (B.a+1) := by
      rintro (h|h|h)
      · omega
      · omega
      · have := f.sh.1 _ h;omega
    exact restore first e ⟨by omega,Or.inl rfl⟩ (.step
      ⟨by omega,Or.inr (Or.inr (Or.inr ⟨p,f.p0,Or.inr ⟨by omega,rfl⟩⟩))⟩ rp ok)
  · subst u
    have r := reach _ f.q0
    have := B.inner _ f.q0
    have e : B.edge (B.rails p q) B.b (B.b+1) := ⟨by omega,Or.inl rfl⟩
    by_cases gap : B.b=q+2
    · exact restore r ⟨by omega,Or.inr (Or.inr (Or.inr ⟨q,f.q0,Or.inl ⟨rfl,gap⟩⟩))⟩ e last
    have ok : ¬B.cut (B.b-1) := by
      rintro (h|h|h)
      · omega
      · omega
      · have := f.sh.1 _ h;omega
    exact restore (.step r ⟨by omega,Or.inr (Or.inr (Or.inr
      ⟨q,f.q0,Or.inl ⟨rfl,by omega⟩⟩))⟩ ok) ⟨by omega,Or.inl (by omega)⟩ e last
  · have := B.inner _ hi
    exact restore (reach _ hi) ⟨by omega,Or.inl (by omega)⟩ ⟨by omega,Or.inl rfl⟩ (finish _ hi)

end P06JumpCut.Board
open P06JumpCut P06JumpCut.Board

theorem solution : ∀ B : P06JumpCut.Board, B.Statement := by
  intro B
  constructor
  · intro J hj hm
    obtain ⟨shape,lower⟩ := necessity hj hm
    exact ⟨shape,(count_near shape) ▸ Finset.card_le_card lower⟩
  intro hs
  obtain ⟨p,q,f⟩ := frame hs
  have hm := rail_min f
  have hj := legal_rails f
  refine ⟨B.rails p q,hj,hm,?_⟩
  rw [Finset.Subset.antisymm (rail_bound f) (necessity hj hm).2,count_near hs]
