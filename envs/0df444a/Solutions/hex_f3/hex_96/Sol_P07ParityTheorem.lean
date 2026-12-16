-- Prove2me | solution 1 for P07ParityTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-15T23:50:40.145663+00:00
-- url     : https://prove2.me/submissions/328ea2a5-a84c-4e4c-af27-e7e982cab725

module
public import Definitions.hex_6e.hex_c8.Def_P07ParityResult
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 750000
namespace AuxBits
open Finset Module Classical
noncomputable section
variable {n k h : ℕ} {G : CNF n k} {a : X k} {x : X n}
private theorem twice (x : F) : x+x=0 := (show ∀ y : ZMod 2, y+y=0 by decide) x
private theorem diff (x y : F) : x+y=0 ↔ x=y := (show ∀ a b : ZMod 2, a+b=0 ↔ a=b by decide) _ _
private theorem plus (x : X n) : x+x=0 := funext fun _ => twice _
private def e (i : Fin n) : X n := Pi.single i 1
private theorem same (x y : F) : x≠y → x=y+1 := (show ∀ a b : F, a≠b → a=b+1 by decide) _ _
private theorem flip (x : X n) (i : Fin n) : (x+e i) i=x i+1 := by simp [e]
private theorem other (x : X n) {i j : Fin n} (ne : j≠i) : (x+e i) j=x j := by simp [e,ne]
private theorem flipOdd (x : X n) (i : Fin n) : odd (x+e i) ↔ ¬odd x := by
  have bit (a : F) : (a+1=1) ↔ a≠1 := (show ∀ a : F, (a+1=1) ↔ a≠1 by decide) _
  simp only [odd,Pi.add_apply,sum_add_distrib]
  rw [show (∑ j, e i j)=1 by simp [e,Pi.single_apply]];exact bit _
private theorem maskWidth (big : 3<n) (ok : represents G) {c : Clause n k} (hc : c∈G) : c.inputs.card≤2 := by
  have b := c.width
  by_contra! e'
  have z : c.aux=∅ := card_eq_zero.mp (by omega)
  have impossible (x) (h : ∀ i∈c.inputs, x i = c.x i) (o : odd x) : False := by
    obtain ⟨a,m⟩ := (ok x).mpr o
    exact m c hc (by simp [active,z]) h
  obtain ⟨i,_,no⟩ := exists_mem_notMem_of_card_lt_card (show c.inputs.card < (univ : Finset (Fin n)).card by simp;omega)
  by_cases q : odd c.x
  · exact impossible c.x (fun _ _ => rfl) q
  · exact impossible (c.x+e i) (fun j hj => other _ (by rintro rfl;exact no hj)) ((flipOdd _ _).mpr q)

private def maj (x y z : X n) : X n := fun i => x i + (y i+x i)*(z i+x i)
private theorem majority (x y z : X n) (i : Fin n) :
    (maj x y z i=x i ∧ maj x y z i=y i) ∨ (maj x y z i=x i ∧ maj x y z i=z i) ∨
      (maj x y z i=y i ∧ maj x y z i=z i) := by
  let M := fun a b c : F => a+(b+a)*(c+a)
  exact (show ∀ a b c : F, (M a b c=a ∧ M a b c=b) ∨ (M a b c=a ∧ M a b c=c) ∨
    (M a b c=b ∧ M a b c=c) by unfold M;decide) _ _ _
private theorem closed (big : 3<n) (ok : represents G) (x y z : X n)
    (sx : sat G a x) (sy : sat G a y) (sz : sat G a z) : sat G a (maj x y z) := by
  intro c hc act matchAll
  have fail (u : X n) (su : sat G a u) : ∃ i ∈ c.inputs, maj x y z i ≠ u i := by
    by_contra! no;exact su c hc act (fun i hi => (no i hi).symm.trans (matchAll i hi))
  obtain ⟨i,hi,xi⟩ := fail x sx
  obtain ⟨j,hj,yj⟩ := fail y sy
  obtain ⟨l,hl,zl⟩ := fail z sz
  have ij : i≠j := by rintro rfl;rcases majority x y z i with h|h|h <;> tauto
  have il : i≠l := by rintro rfl;rcases majority x y z i with h|h|h <;> tauto
  have jl : j≠l := by rintro rfl;rcases majority x y z j with h|h|h <;> tauto
  have sub : ({i,j,l} : Finset _) ⊆ c.inputs := by
    intro t ht;simp only [mem_insert,mem_singleton] at ht;rcases ht with rfl|rfl|rfl <;> assumption
  have b := (card_le_card sub).trans (maskWidth big ok hc)
  rw [card_eq_three.mpr ⟨i,j,l,ij,il,jl,rfl⟩] at b;omega

private def dot (n) : LinearMap.BilinForm F (X n) :=
  LinearMap.mk₂ F (fun v w => ∑ i, v i * w i)
    (by intro x y z;simp [add_mul,sum_add_distrib])
    (by intro c x y;simp [mul_assoc,mul_sum])
    (by intro x y z;simp [mul_add,sum_add_distrib])
    (by intro c x y;simp only [Pi.smul_apply,smul_eq_mul,mul_sum];apply sum_congr rfl;intros;ring)
private theorem dotE (i : Fin n) (v : X n) : dot n v (e i) = v i := by simp [dot,e,Pi.single_apply]
private theorem sizeOrth (L : Submodule F (X n)) :
    finrank F L + finrank F ((dot n).orthogonal L) = n := by
  have z : (dot n).ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr;intro x h;funext i
    rw [←dotE i x,h];rfl
  rw [LinearMap.BilinForm.finrank_add_finrank_orthogonal',z,inf_bot_eq,finrank_bot];simp [X]
private def fiber (G : CNF n k) (a : X k) := univ.filter (sat G a)
private def space (G : CNF n k) (a : X k) (x : X n) :=
  Submodule.span F {v | ∃ y, sat G a y ∧ v=y+x}
private theorem inside (x) {y} (h : sat G a y) : y+x ∈ space G a x := Submodule.subset_span ⟨y,h,rfl⟩
private theorem perp (big : 3<n) (ok : represents G) (sx : sat G a x) :
    space G a x ≤ (dot n).orthogonal (space G a x) := by
  have pair (u v : X n) (su : sat G a u) (sv : sat G a v) : dot n (u+x) (v+x)=0 := by
    have o : (∑ i, maj x u v i) = 1 := (ok _).mp ⟨a,closed big ok _ _ _ sx su sv⟩
    have q : (∑ i, x i)=1 := (ok _).mp ⟨a,sx⟩
    unfold maj at o;rw [sum_add_distrib,q,add_eq_left] at o
    exact o
  intro y hy;apply LinearMap.BilinForm.mem_orthogonal_iff.mpr;intro z hz
  induction hz using Submodule.span_induction with
  | mem z h =>
    obtain ⟨u,su,rfl⟩ := h
    induction hy using Submodule.span_induction with
    | mem y h => obtain ⟨v,sv,rfl⟩ := h;exact pair u v su sv
    | zero => simp
    | add v w _ _ hv hw => rw [map_add,hv,hw,zero_add]
    | smul r v _ hv => rw [map_smul,hv,smul_zero]
  | zero => simp
  | add v w _ _ hv hw => simp [hv,hw]
  | smul r v _ hv => simp [hv]

private theorem capacity (ok : represents G) (a : X k) (big : 3<n) (dim : n=2*h) :
    (fiber G a).card ≤ 2^h ∧ ((fiber G a).card=2^h →
      ∀ x, sat G a x → (space G a x = (dot n).orthogonal (space G a x)) ∧
      ∀ v ∈ space G a x, sat G a (x+v)) := by
  have key (x) (sx : sat G a x) :
      (fiber G a).card ≤ 2^h ∧ ((fiber G a).card=2^h → space G a x = (dot n).orthogonal (space G a x) ∧
        ∀ v ∈ space G a x, sat G a (x+v)) := by
    let L := space G a x
    let f : ↥(fiber G a) → L := fun y => ⟨y.val+x,inside _ (mem_filter.mp y.property).2⟩
    have inj : Function.Injective f := fun _ _ e => Subtype.ext (add_right_cancel (congrArg Subtype.val e))
    have le : L ≤ (dot n).orthogonal L := perp big ok sx
    have rk := sizeOrth L;have lc := Submodule.finrank_mono le
    haveI : Fintype L := Fintype.ofFinite _
    have count : Fintype.card L = 2^finrank F L := by rw [Module.card_eq_pow_finrank (K:=F),ZMod.card]
    have small : finrank F L ≤ h := by omega
    have left := Fintype.card_le_of_injective f inj
    rw [Fintype.card_coe,count] at left
    refine ⟨left.trans (Nat.pow_le_pow_right (by decide) small),?_⟩
    intro e;rw [e] at left;have high := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp left
    have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨inj,by rw [Fintype.card_coe,count,e,show finrank F L=h by omega]⟩
    have dims : finrank F L = finrank F ((dot n).orthogonal L) := by omega
    refine ⟨Submodule.eq_of_le_of_finrank_eq le dims,?_⟩
    intro v hv;obtain ⟨y,hy⟩ := bij.2 ⟨v,hv⟩
    have ee : y.val+x=v := congrArg Subtype.val hy
    rw [←ee,add_comm y.val,←add_assoc,plus,zero_add];exact (mem_filter.mp y.property).2
  constructor
  · by_cases e : (fiber G a).Nonempty
    · obtain ⟨x,hx⟩ := e;exact (key _ (mem_filter.mp hx).2).1
    · rw [not_nonempty_iff_eq_empty.mp e,card_empty];exact Nat.zero_le _
  · exact fun e x hx => (key x hx).2 e

private theorem packed (ok : represents G) (big : 3<n) (dim : n=2*h) (small : k<h) :
    k+1=h ∧ (∀ a, (fiber G a).card=2^h) ∧ ∀ x a b, sat G a x → sat G b x → a=b := by
  let hit := fun x : X n => if odd x then 1 else (0:ℕ)
  let count := fun x => (univ.filter (fun a => sat G a x)).card
  let i : Fin n := ⟨0,by omega⟩
  have mass : 2 * (∑ x, hit x) = 2^n := by
    rw [two_mul];conv_lhs => rhs;rw [←Equiv.sum_comp (Equiv.addRight (e i)) hit]
    rw [←sum_add_distrib]
    have one (x) : hit x + hit ((Equiv.addRight (e i)) x) = 1 := by
      change hit x + hit (x+e i)=1;unfold hit;rw [flipOdd];by_cases h : odd x <;> simp [h]
    simp_rw [one];simp [X,F,ZMod.card]
  have inc (x) (_ : x ∈ univ) : hit x ≤ count x := by
    unfold hit;split
    · next hx => obtain ⟨b,hb⟩ := (ok x).mpr hx;exact card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
    · exact Nat.zero_le _
  have eq : (∑ x, count x) = ∑ a, (fiber G a).card := by
    unfold count fiber
    simp_rw [card_eq_sum_ones, sum_filter];rw [sum_comm]
  have lim (a : X k) (_ : a∈univ) : (fiber G a).card ≤ 2^h := (capacity ok _ big dim).1
  have cap : 2 * (∑ _ : X k, 2^h) ≤ 2^n := by
    simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,F,ZMod.card,smul_eq_mul]
    rw [←pow_add,←pow_succ'];exact Nat.pow_le_pow_right (by decide) (by omega)
  have l := sum_le_sum inc;have r := sum_le_sum lim
  have satall := (sum_eq_sum_iff_of_le lim).mp (by omega)
  have unique := (sum_eq_sum_iff_of_le inc).mp (by omega)
  have equal : 2 * (∑ _ : X k, 2^h) = 2^n := by omega
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,F,ZMod.card,smul_eq_mul] at equal
  rw [←pow_add,←pow_succ'] at equal
  have low := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp equal.ge
  refine ⟨by omega,fun a => satall _ (mem_univ _),?_⟩
  intro x a b u v
  have c : count x ≤ 1 := by rw [←unique x (mem_univ _)];unfold hit;split <;> omega
  exact card_le_one.mp c a (mem_filter.mpr ⟨mem_univ _,u⟩) b (mem_filter.mpr ⟨mem_univ _,v⟩)

private def Full (G : CNF n k) (a) := ∀ x, sat G a x → space G a x = (dot n).orthogonal (space G a x) ∧
  ∀ v ∈ space G a x, sat G a (x+v)
private theorem hasBoth (h : Full G a) (x) (sx : sat G a x) (i) (b : F) : ∃ y, sat G a y ∧ y i=b := by
  by_contra! no
  have w : e i ∈ (dot n).orthogonal (space G a x) := by
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr;intro z hz;rw [dotE]
    induction hz using Submodule.span_induction with
    | mem z t =>
      obtain ⟨y,hy,rfl⟩ := t
      exact (diff _ _).mpr ((same _ _ (no y hy)).trans (same _ _ (no x sx)).symm)
    | zero => rfl
    | add v w _ _ hv hw => simp [hv,hw]
    | smul r v _ hv => simp [hv]
  have m : e i ∈ space G a x := (h x sx).1.symm ▸ w
  have q := LinearMap.BilinForm.mem_orthogonal_iff.mp w _ m
  change dot n (e i) (e i) = 0 at q
  rw [dotE] at q;simp [e] at q
private theorem affine (h : Full G a) {x y z} (u : sat G a x) (v : sat G a y) (w : sat G a z) :
    sat G a (x+(y+z)) := by
  have ok := (h x u).2 _ ((space G a x).add_mem (inside x v) (inside x w))
  rw [add_add_add_comm y x z x,plus,add_zero] at ok;exact ok

/-- Inside a full fiber, even one forbidden pattern on a pair fixes its parity. -/
private theorem relation (h : Full G a) (u) (su : sat G a u) (i j : Fin n) (x : X n)
    (forbid : ∀ y, sat G a y → y i=x i+1 → y j=x j → False) :
    ∀ y, sat G a y → y i+x i=y j+x j := by
  obtain ⟨z,hz,zi⟩ := hasBoth h u su i (x i+1)
  obtain ⟨w,hw,wj⟩ := hasBoth h u su j (x j)
  have zj := same _ _ (forbid _ hz zi)
  have wi : w i=x i := by by_contra ne;exact forbid _ hw (same _ _ ne) wj
  intro y hy
  have aux : y i=x i+1 → y j=x j → False := forbid _ hy
  have aux' : y i=x i → y j=x j+1 → False := by
    intro l r;apply forbid _ (affine h hy hz hw)
    · simp only [Pi.add_apply,l,zi,wi];rw [add_comm (x i+1),←add_assoc,twice,zero_add]
    · simp only [Pi.add_apply,r,zj,wj];rw [←add_assoc,twice,zero_add]
  exact (show ∀ a b c d : F, (a=c+1 → b=d → False) → (a=c → b=d+1 → False) →
      a+c=b+d by decide) _ _ _ _ aux aux'
private theorem rotate (h : Full G a) (u) (su : sat G a u) (i j : Fin n) (x : X n)
    (rel : ∀ y, sat G a y → y i+x i=y j+x j) : sat G a (u+(e i+e j)) := by
  apply (h u su).2;rw [(h u su).1];apply LinearMap.BilinForm.mem_orthogonal_iff.mpr;intro z hz
  rw [map_add,dotE,dotE,diff]
  induction hz using Submodule.span_induction with
  | mem z t =>
    obtain ⟨y,hy,rfl⟩ := t
    have pair := congrArg₂ (· + ·) (rel y hy) (rel u su)
    rw [add_add_add_comm,add_add_add_comm (y j),twice,twice,add_zero,add_zero] at pair;exact pair
  | zero => rfl
  | add v w _ _ hv hw => simp [hv,hw]
  | smul r v _ hv => simp [hv]

private theorem protector (big : 3<n) (ok : represents G) (full : Full G a) (sx : sat G a x) (i : Fin n) :
    ∃ j : Fin n, j≠i ∧ ∃ S : Finset (Fin k), S.card≤1 ∧
      ∀ b, (∀ t ∈ S, b t=a t) → ∀ y, sat G b y → y i=x i+1 → y j=x j → False := by
  have no : ¬sat G a (x+e i) := fun h => ((flipOdd x i).mp ((ok _).mp ⟨a,h⟩)) ((ok _).mp ⟨a,sx⟩)
  unfold sat avoids at no;push Not at no
  obtain ⟨c,hc,act,hit⟩ := no
  have hi : i∈c.inputs := by
    by_contra h;apply sx c hc act;intro j hj
    exact (other x (i:=i) (j:=j) (by rintro rfl;exact h hj)).symm.trans (hit j hj)
  have h2 : c.inputs.card=2 := by
    have b := maskWidth big ok hc;by_contra e'
    have one := card_le_one.mp (show c.inputs.card≤1 by omega)
    obtain ⟨z,hz,v⟩ := hasBoth full x sx i (c.x i)
    apply hz c hc act;intro r hr;rw [one r hr i hi,v]
  obtain ⟨j,hj,ne⟩ := exists_mem_notMem_of_card_lt_card (show ({i} : Finset _).card < c.inputs.card by simp [h2])
  have diff : j≠i := by simpa using ne
  have eq := eq_of_subset_of_card_le (show ({i,j} : Finset _) ⊆ c.inputs by
      intro t ht;simp only [mem_insert,mem_singleton] at ht;rcases ht with rfl|rfl <;> assumption)
    (show c.inputs.card≤({i,j} : Finset _).card by rw [h2,card_pair diff.symm])
  refine ⟨j,diff,c.aux,by have := c.width;omega,?_⟩
  intro b eb y hy yi yj;apply hy c hc (fun t ht => (eb t ht).trans (act t ht))
  intro r hr;rw [←eq] at hr
  rcases mem_insert.mp hr with h|h
  · subst r;rw [yi,←hit i hi,flip]
  · obtain rfl := mem_singleton.mp h;rw [yj,←hit _ hj,other _ diff]

private def dist (x y : X n) := univ.filter (fun i => y i≠x i)
private theorem gain {x y : X n} (i j : Fin n) (ne : j≠i) (hi : y i≠x i) (hj : y j≠x j) :
    (dist x (y+(e i+e j))).card < (dist x y).card := by
  apply card_lt_card
  have si : (y+(e i+e j)) i = x i := by
    rw [←add_assoc,other _ ne.symm,flip,same _ _ hi,add_assoc,twice,add_zero]
  have sj : (y+(e i+e j)) j = x j := by
    rw [←add_assoc,flip,other _ ne,same _ _ hj,add_assoc,twice,add_zero]
  constructor
  · intro t ht;have u := (mem_filter.mp ht).2
    have ti : t≠i := by rintro rfl;exact u si
    have tj : t≠j := by rintro rfl;exact u sj
    rw [←add_assoc,other _ tj,other _ ti] at u;exact mem_filter.mpr ⟨mem_univ _,u⟩
  · exact fun m => (mem_filter.mp (m (mem_filter.mpr ⟨mem_univ _,hi⟩))).2 si

private theorem lower : LowerBound := by
  intro h k hh G ok
  by_contra! small
  let n := 2*h
  have big : 3<n := by dsimp [n];omega
  obtain ⟨num,all,one⟩ := packed ok big (show 2*h = 2*h from rfl) small
  have full (b : X k) : Full G b := (capacity ok b big (show 2*h=2*h from rfl)).2 (all b)
  have someSat (b : X k) : (fiber G b).Nonempty := card_pos.mp (by rw [all];exact pow_pos (by decide) _)
  let a : X k := 0
  obtain ⟨x,hx⟩ := someSat a
  have sx := (mem_filter.mp hx).2
  choose m ne S cap protect using protector big ok (full a) sx
  have rel (i : Fin n) := relation (full a) x sx i (m i) x (protect i a (fun _ _ => rfl))
  have both (i : Fin n) := rotate (full a) x sx i (m i) x (rel i)
  have invol (i : Fin n) : m (m i)=i := by
    by_contra w
    have eq := rel (m i) _ (both i)
    rw [←add_assoc,flip,other _ (ne i),other _ (ne (m i)),other _ w,twice,add_comm (x (m i)) 1,
      add_assoc,twice,add_zero] at eq
    exact one_ne_zero eq
  let broken := fun t => univ.filter fun i => t∈S i
  have atLeast (t : Fin k) : 4 ≤ (broken t).card := by
    let b := a+e t
    have unequal : a≠b := by
      intro ab;have q := congrFun ab t;unfold b at q;rw [flip] at q
      exact one_ne_zero (add_left_cancel ((add_zero (a t)).trans q)).symm
    obtain ⟨y,hy,least⟩ := exists_min_image (fiber G b) (fun y => (dist x y).card) (someSat b)
    have sy := (mem_filter.mp hy).2
    have far : ∀ z, sat G a z → z≠y := by intro z sz zy;subst z;exact unequal (one y _ _ sz sy)
    have lost (i : Fin n) (d : y i≠x i ∨ y (m i)≠x (m i)) : i∈broken t := by
      apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩;by_contra w
      have hold : ∀ z ∈ S i, b z = a z := fun z hz => other a (by rintro rfl;exact w hz)
      have edge := relation (full b) y sy i (m i) x (protect i b hold)
      have iff : y i=x i ↔ y (m i)=x (m i) := by
        rw [←diff (y i) (x i),edge y sy,diff]
      have l : y i≠x i := d.elim id (fun k => mt iff.mp k)
      have r : y (m i)≠x (m i) := mt iff.mpr l
      have z := rotate (full b) y sy i (m i) x edge
      exact not_lt_of_ge (least _ (mem_filter.mpr ⟨mem_univ _,z⟩)) (gain i (m i) (ne i) l r)
    have two (i : Fin n) (d : y i≠x i) : ({i,m i} : Finset _) ⊆ broken t := by
      have e := lost i (.inl d);have f := lost (m i) (.inr (by rw [invol];exact d))
      intro r hr;simp only [mem_insert,mem_singleton] at hr;rcases hr with rfl|rfl <;> assumption
    obtain ⟨i,di⟩ : ∃ i, y i≠x i := by by_contra! w;exact far _ sx (funext w).symm
    obtain ⟨j,dj,ji,jm⟩ : ∃ j, y j≠x j ∧ j≠i ∧ j≠m i := by
      by_contra! no
      let z := x+(e i+e (m i))
      have sz : sat G a z := both i
      apply far z sz
      have outside (j) (hj : j≠m i) : y j=z j := by
        unfold z;rw [←add_assoc,other _ hj]
        by_cases ji : j=i
        · subst j;rw [flip];exact same _ _ di
        · rw [other _ ji];by_contra d;exact hj (no j d ji)
      have oz : (∑ j, z j)=1 := (ok _).mp ⟨a,sz⟩
      have oy : (∑ j, y j)=1 := (ok _).mp ⟨b,sy⟩
      have eq : (∑ j ∈ univ.erase (m i), y j) = ∑ j ∈ univ.erase (m i), z j :=
        sum_congr rfl (fun j hj => outside j (mem_erase.mp hj).1)
      rw [←add_sum_erase _ _ (mem_univ (m i)),eq] at oy
      rw [←add_sum_erase _ _ (mem_univ (m i))] at oz
      funext j;by_cases p : j=m i
      · subst j;exact add_right_cancel (oz.trans oy.symm)
      · exact (outside _ p).symm
    have mi : m j≠i := fun q => jm (by rw [←q,invol])
    have mj : m j≠m i := fun q => ji ((invol j).symm.trans ((congrArg m q).trans (invol i)))
    have dis : Disjoint ({i,m i} : Finset _) {j,m j} := by
      simp [ji,jm,mi,mj]
    have e := card_le_card (union_subset (two i di) (two j dj))
    rw [card_union_of_disjoint dis,card_pair (ne i).symm,card_pair (ne j).symm] at e;exact e
  have cost : (∑ t, (broken t).card) = ∑ i, (S i).card := by
    unfold broken;simp_rw [card_eq_sum_ones,sum_filter];rw [sum_comm]
    simp
  have l := sum_le_sum (s:=univ) (f:=fun _ => 4) (g:=fun t => (broken t).card) (fun t _ => atLeast t)
  have r := sum_le_sum (s:=univ) (f:=fun i => (S i).card) (g:=fun _ => 1) (fun i _ => cap i)
  rw [cost] at l
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at l r
  omega
end
end AuxBits

theorem solution : AuxBits.LowerBound := by
  exact AuxBits.lower
