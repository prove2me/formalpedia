-- Prove2me | solution 1 for P07ATheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T00:07:11.821398+00:00
-- url     : https://prove2.me/submissions/1683bb74-04aa-40c6-b4fa-d23912118134

module
public import Definitions.hex_f6.hex_bd.Def_P07AResult
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 660000
open Classical Finset Module QFilter
namespace QFilter
noncomputable section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
variable {f g : X → K} {d : ℕ}

private theorem dich (a : K) : a = 0 ∨ a = 1 := by
  have : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  exact this a
private theorem k2 (a : K) : a + a = 0 := CharTwo.add_self_eq_zero _
private theorem plusK (a b : K) : a + (a + b) = b := by rw [← add_assoc,k2,zero_add]
private theorem plusK' (a b : K) : a + b + b = a := by rw [add_assoc,k2,add_zero]
private theorem cancelK {a b : K} : a+b=0 ↔ a=b := by
  constructor
  · intro h; exact add_right_cancel (h.trans (k2 b).symm)
  · rintro rfl; exact k2 _
private theorem addK {a b c : K} : a+b=c ↔ a=c+b := by
  constructor
  · intro h; rw [←h,plusK']
  · intro h; rw [h,plusK']
private theorem bzero (d : ℕ) : Below d (fun _ : X => 0) := by
  induction d with
  | zero => exact fun _ => rfl
  | succ d ih =>
    intro u
    exact ih
private theorem bconstant (d : ℕ) (a : K) : Below (d+1) (fun _ : X => a) := by
  intro u
  convert bzero (X:=X) d using 1
  funext x
  exact k2 a
private theorem bf1 (hf : Below 1 f) (x : X) : f x = f 0 := by
  simpa [diff,cancelK] using hf x 0
private theorem badd (hf : Below d f) (hg : Below d g) : Below d (fun x => f x + g x) := by
  induction d generalizing f g with
  | zero => intro x; exact (congrArg₂ (· + ·) (hf x) (hg x)).trans (zero_add 0)
  | succ d ih =>
    intro x
    convert ih (hf x) (hg x) using 1
    funext z
    exact add_add_add_comm _ _ _ _
private theorem bmono (hf : Below d f) {e : ℕ} (he : d ≤ e) : Below e f := by
  induction d generalizing f e with
  | zero =>
    have h : f = fun _ => 0 := funext hf
    rw [h]; exact bzero _
  | succ d ih =>
    cases e with
    | zero => omega
    | succ e => exact fun u => ih (hf u) (by omega)
private theorem bdiff (hf : Below d f) (u : X) : Below (d-1) (diff f u) := by
  cases d with
  | zero => intro x; simp [diff,hf _,k2]
  | succ e => exact hf u
private theorem bpull (hf : Below d f) (p : Y → X) (lin : Y → X)
    (tr : ∀ y u, p (y+u) = p y + lin u) : Below d (fun y => f (p y)) := by
  induction d generalizing f with
  | zero => exact fun y => hf _
  | succ d ih =>
    intro u
    convert ih (hf (lin u)) using 1
    funext y
    simp only [diff,tr]
private theorem bprod {a b : ℕ} (hf : Below (a+1) f) (hg : Below b g) :
    Below (a+b) (fun x => f x * g x) := by
  induction a generalizing f b g with
  | zero =>
    rw [zero_add]
    rcases dich (f 0) with h|h
    · convert bzero (X:=X) b using 1; funext x; rw [bf1 hf x,h,zero_mul]
    · convert hg using 1; funext x; rw [bf1 hf x,h,one_mul]
  | succ a ih =>
    induction b generalizing g with
    | zero =>
      convert bzero (X:=X) (a+1+0) using 1; funext x; rw [hg x,mul_zero]
    | succ b ib =>
      rw [Nat.add_succ]
      intro u
      have s := ih (hf u) (bpull hg (fun x => x+u) id (by intros; simp [add_right_comm]))
      rw [show a+(b+1)=a+1+b by omega] at s
      convert badd s (ib (hg u)) using 1
      funext x
      simp only [diff,add_mul,mul_add]
      rw [add_assoc,← add_assoc (f x * g (x+u)),k2,zero_add]
private theorem btrim {a : ℕ} (hf : Below (a+1) f) (hg : Below (d-a) g) :
    Below d (fun x => f x * g x) := by
  by_cases h : a ≤ d
  · simpa [Nat.add_sub_of_le h] using bprod hf hg
  rw [Nat.sub_eq_zero_of_le (by omega)] at hg
  convert bzero (X:=X) d using 1
  funext x; rw [hg x,mul_zero]

private theorem blinear (p : X → K) (h : ∀ x y, p (x+y) = p x + p y) : Below 2 p := by
  intro u
  convert bconstant (X:=X) 0 (p u) using 1
  funext x
  rw [diff,h,add_comm (p x) _,plusK']
private theorem bdelta (hf : Below 2 f) (x u : X) : f (x+u) + f x = f u + f 0 := by
  simpa [diff] using bf1 (hf u) x

private abbrev Ball (V : Type) [AddCommGroup V] (d : ℕ) := {f : V → K // Below d f}
private def read0 (f : K × X → K) (x : X) := f (0,x)
private def slope (f : K × X → K) (x : X) := f (1,x) + f (0,x)
private theorem at0 {P : K × X → K} (h : Below d P) : Below d (read0 P) :=
  bpull h (fun x => (0,x)) (fun x => (0,x)) (by intros; simp)
private theorem at1 {P : K × X → K} (h : Below d P) : Below (d-1) (slope P) := by
  convert at0 (bdiff h (1,0)) using 1
  funext x
  simp [read0,slope,diff,Prod.mk_add_mk]
private theorem project {p : X → K} (hf : Below d p) : Below d (fun y : K × X => p y.2) :=
  bpull hf Prod.snd Prod.snd (by intros; rfl)
private theorem binverse {P : K × X → K} (h : Below d (read0 P)) (j : Below (d-1) (slope P)) :
    Below d P := by
  have fst : Below 2 (fun x : K × X => x.1) := blinear _ (by intros; rfl)
  convert badd (project h) (btrim (a:=1) fst (project j)) using 1
  funext ⟨a,x⟩
  rcases dich a with rfl|rfl <;> simp [read0,slope,add_comm (P (1,x)),plusK]

private def splitE (X : Type) [AddCommGroup X] (d : ℕ) :
    Ball (K × X) d ≃ Ball X d × Ball X (d-1) where
  toFun f := (⟨read0 f.1,at0 f.2⟩,⟨slope f.1,at1 f.2⟩)
  invFun t := ⟨fun x => t.1.1 x.2 + x.1 * t.2.1 x.2,
    badd (project t.1.2) (btrim (a:=1) (blinear _ (by intros;rfl)) (project t.2.2))⟩
  left_inv f := by
    ext ⟨a,x⟩
    rcases dich a with rfl|rfl <;> simp [read0,slope,add_comm (f.1 (1,x)),plusK]
  right_inv t := by
    apply Prod.ext <;> apply Subtype.ext <;> funext x
    · simp [read0]
    · simp [slope,add_comm (t.2.1 x),plusK',plusK,add_right_comm,k2]

private def more (q : X → K) (x : K × K × X) := x.1 * x.2.1 + q x.2.2
private def rootB (h : K × K × X → K) := read0 (slope h)
private def rootC (h : K × K × X → K) := slope (read0 h)
private def rootD (h : K × K × X → K) := slope (slope h)

private def stitch (q D B C : X → K) (z : K × K × X) :=
  (1+more q z) * D z.2.2 + (1+z.1) * B z.2.2 + (1+z.2.1) * C z.2.2

private theorem pairLow (q : X → K) (hq : Below 3 q) : Below 3 (more q) := by
  have l : Below 2 (fun z : K × K × X => z.1) := blinear _ (by intros; rfl)
  have r : Below 2 (fun z : K × K × X => z.2.1) := blinear _ (by intros; rfl)
  exact badd (bprod (a:=1) l r) (project (project hq))

private theorem stLow (q D B C : X → K) (hq : Below 3 q) (hD : Below (d-2) D)
    (hB : Below (d-1) B) (hC : Below (d-1) C) : Below d (stitch q D B C) := by
  have l : Below 2 (fun z : K × K × X => z.1) := blinear _ (by intros; rfl)
  have r : Below 2 (fun z : K × K × X => z.2.1) := blinear _ (by intros; rfl)
  exact badd (badd (btrim (a:=2) (badd (bconstant 2 1) (pairLow q hq)) (project (project hD)))
    (btrim (a:=1) (badd (bconstant 1 1) l) (project (project hB))))
    (btrim (a:=1) (badd (bconstant 1 1) r) (project (project hC)))

private theorem packValid (q : X → K) (h : Anns (more q) d) :
    Below (d-2) (rootD h.1) ∧ (Below (d-1) (rootB h.1) ∧ ∀ x, q x * rootB h.1 x = 0) ∧
    (Below (d-1) (rootC h.1) ∧ ∀ x, q x * rootC h.1 x = 0) := by
  refine ⟨at1 (at1 h.2.1),⟨at0 (at1 h.2.1),?_⟩,⟨at1 (at0 h.2.1),?_⟩⟩
  · intro x
    simpa [rootB,read0,slope,more,mul_add] using congrArg₂ (· + ·) (h.2.2 (1,0,x)) (h.2.2 (0,0,x))
  · intro x
    simpa [rootC,read0,slope,more,mul_add] using congrArg₂ (· + ·) (h.2.2 (0,1,x)) (h.2.2 (0,0,x))

private theorem stValid (q D B C : X → K) (hB : ∀ x, q x * B x = 0)
    (hC : ∀ x, q x * C x = 0) (z : K × K × X) : more q z * stitch q D B C z = 0 := by
  obtain ⟨a,b,x⟩ := z
  have core : ∀ a b q d r s : K, q*r = 0 → q*s = 0 →
      (a*b+q)*((1+(a*b+q))*d+(1+a)*r+(1+b)*s)=0 := by decide
  exact core a b (q x) (D x) (B x) (C x) (hB x) (hC x)

private theorem stInv (q : X → K) (h : Anns (more q) d) :
    stitch q (rootD h.1) (rootB h.1) (rootC h.1) = h.1 := by
  funext ⟨a,b,x⟩
  have base : ∀ a b q p r s t : K, q*p=0 → q*r=0 → q*s=0 → (1+q)*t=0 →
      (1+(a*b+q))*((t+s)+(r+p)) + (1+a)*(r+p) + (1+b)*(s+p) =
        if a = 0 then (if b = 0 then p else s) else (if b = 0 then r else t) := by decide
  have hx := base a b (q x) (h.1 (0,0,x)) (h.1 (1,0,x)) (h.1 (0,1,x)) (h.1 (1,1,x))
    (by simpa [more] using h.2.2 (0,0,x)) (by simpa [more] using h.2.2 (1,0,x))
    (by simpa [more] using h.2.2 (0,1,x)) (by simpa [more] using h.2.2 (1,1,x))
  rcases dich a with rfl|rfl <;> rcases dich b with rfl|rfl <;>
    simpa only [stitch,more,rootB,rootC,rootD,slope,read0,ite_true,ite_false,
      if_pos rfl,if_neg one_ne_zero] using hx

private theorem stOut (q D B C : X → K) :
    rootD (stitch q D B C) = D ∧ rootB (stitch q D B C) = B ∧ rootC (stitch q D B C) = C := by
  have core : ∀ q d r s : K,
    let p := fun a b : K => (1+(a*b+q))*d+(1+a)*r+(1+b)*s
    ((p 1 1 + p 0 1) + (p 1 0 + p 0 0) = d) ∧
      (p 1 0 + p 0 0 = r) ∧ (p 0 1 + p 0 0 = s) := by decide
  exact ⟨funext fun x => (core (q x) (D x) (B x) (C x)).1,
    funext fun x => (core (q x) (D x) (B x) (C x)).2.1,
    funext fun x => (core (q x) (D x) (B x) (C x)).2.2⟩

private def hyper (q : X → K) (hq : Below 3 q) (d : ℕ) :
    Anns (more q) d ≃ Ball X (d-2) × Anns q (d-1) × Anns q (d-1) where
  toFun h := (⟨rootD h.1,(packValid q h).1⟩,⟨rootB h.1,(packValid q h).2.1⟩,⟨rootC h.1,(packValid q h).2.2⟩)
  invFun v := ⟨stitch q v.1.1 v.2.1.1 v.2.2.1,
    stLow _ _ _ _ hq v.1.2 v.2.1.2.1 v.2.2.2.1,stValid _ _ _ _ v.2.1.2.2 v.2.2.2.2⟩
  left_inv h := Subtype.ext (stInv q h)
  right_inv v := by
    have cv := stOut q v.1.1 v.2.1.1 v.2.2.1
    exact Prod.ext (Subtype.ext cv.1) (Prod.ext (Subtype.ext cv.2.1) (Subtype.ext cv.2.2))

variable [Module K X] [Module K Y]

private theorem dup (x : X) : x+x=0 := by
  have h := congrArg (fun a : K => a • x) (k2 1)
  simpa only [add_smul,one_smul,zero_smul] using h

private theorem linK (g : X → K) (h : Below 2 g) :
    ∃ L : X →ₗ[K] K, ∀ x, g x = L x + g 0 := by
  let F := fun x => g x + g 0
  have hadd : ∀ x u, F (x+u) = F x + F u := by
    intro x u
    unfold F
    calc
      _ = (g u + g 0 + g x) + g 0 := by rw [←bdelta h x u,plusK']
      _ = _ := by abel
  let L : X →ₗ[K] K := {
    toFun := F
    map_add' := hadd
    map_smul' := by
      intro a x
      rcases dich a with rfl|rfl <;> simp [F,k2] }
  exact ⟨L,fun x => (plusK' (g x) (g 0)).symm⟩

private def affine (e : Y ≃ₗ[K] X) (a : X) : Y ≃ X where
  toFun y := e y + a
  invFun x := e.symm (x+a)
  left_inv y := by simp [add_assoc,dup]
  right_inv x := by simp [add_assoc,dup]

private theorem moveLow (e : Y ≃ₗ[K] X) (a : X) :
    Below d f ↔ Below d (fun z => f (e z + a)) := by
  constructor
  · intro h
    exact bpull h (fun z => e z + a) e (by intros; rw [map_add,add_right_comm])
  · intro h
    have h0 := bpull h (fun z => e.symm (z+a)) e.symm (by intros; rw [add_right_comm,map_add])
    simpa [add_assoc,dup] using h0

private theorem moved (e : Y ≃ₗ[K] X) (a : X) (f : X → K) (d : ℕ) :
    Nonempty (Anns f d ≃ Anns (fun z => f (e z+a)) d) := by
  let E := affine e a
  exact ⟨{
    toFun := fun x => ⟨fun z => x.val (e z+a),(moveLow e a).mp x.2.1,fun y => x.2.2 _⟩
    invFun := fun y => ⟨fun x => y.val (E.symm x), (moveLow e a).mpr (by
      change Below d (fun z => y.val (E.symm (E z)))
      simpa using y.2.1),fun x => by
        have hi : f (E (E.symm x)) * y.val (E.symm x) = 0 := y.2.2 _
        simpa using hi⟩
    left_inv := fun x => Subtype.ext (funext fun z => congrArg x.val (E.apply_symm_apply z))
    right_inv := fun y => Subtype.ext (funext fun z => congrArg y.val (E.symm_apply_apply z)) }⟩

private def radEquiv (e : Y ≃ₗ[K] X) (a : X) (f : X → K) :
    Rad (fun z => f (e z+a)) ≃ Rad f := by
  refine Equiv.subtypeEquiv e.toEquiv ?_
  intro v
  have get (z : Y) : diff (fun z => f (e z+a)) v z = diff f (e v) (e z+a) := by
    simp only [diff,map_add,add_right_comm (e z) (e v) a]
  constructor
  · intro h x y
    obtain ⟨p,rfl⟩ := (affine e a).surjective x
    obtain ⟨q,rfl⟩ := (affine e a).surjective y
    exact (get p).symm.trans ((h _ _).trans (get q))
  · intro h x y; exact (get x).trans ((h _ _).trans (get y).symm)

private theorem radPair (q : X → K) (v : K × K × X) :
    (∀ a b, diff (more q) v a = diff (more q) v b) ↔
      v.1=0 ∧ v.2.1=0 ∧ ∀ x y, diff q v.2.2 x = diff q v.2.2 y := by
  obtain ⟨a,b,z⟩ := v
  have ev (i j : K) (x : X) : diff (more q) (a,b,z) (i,j,x) =
      i*b + a*j + a*b + diff q z x := by
    simp only [diff,more,Prod.fst_add,Prod.snd_add]
    have ex : ∀ i j a b p r : K,
        ((i+a)*(j+b)+p)+(i*j+r) = i*b+a*j+a*b+(p+r) := by decide
    exact ex _ _ _ _ _ _
  constructor
  · intro h
    have e0 := h (0,1,0) (0,0,0)
    have e1 := h (1,0,0) (0,0,0)
    rw [ev,ev] at e0 e1
    have ha : a=0 := by simpa using e0
    have hb : b=0 := by simpa using e1
    refine ⟨ha,hb,fun x y => ?_⟩
    have ht := h (0,0,x) (0,0,y)
    rw [ev,ev] at ht
    simpa using ht
  · rintro ⟨ha,hb,h⟩ ⟨i,j,x⟩ ⟨k,l,y⟩
    rw [ev,ev]; simp [show a=0 from ha,show b=0 from hb,h x y]

private def radReduction (q : X → K) : Rad (more q) ≃ Rad q where
  toFun v := ⟨v.1.2.2,((radPair q _).mp v.2).2.2⟩
  invFun u := ⟨(0,0,u.1),(radPair q _).mpr ⟨rfl,rfl,u.2⟩⟩
  left_inv v := by
    obtain ⟨a,b,_⟩ := (radPair q _).mp v.2
    exact Subtype.ext (Prod.ext a.symm (Prod.ext b.symm rfl))
  right_inv _ := rfl

private theorem sumK (p : K → ℤ) : ∑ x, p x = p 0 + p 1 := by
  have all : (Finset.univ : Finset K) = {0,1} := by decide
  rw [all,Finset.sum_pair (by decide : (0 : K) ≠ 1)]
private theorem biasPair [Fintype X] (q : X → K) : bias (more q) = 2 * bias q := by
  let g (x : X) : ℤ := if q x = 0 then 1 else -1
  have flip (x : X) : (if 1 + q x = 0 then (1:ℤ) else -1) = -g x := by
    rcases dich (q x) with a|a <;> simp [g,a,k2]
  unfold bias
  rw [Fintype.sum_prod_type,sumK]
  simp only [Fintype.sum_prod_type,sumK,more,zero_mul,one_mul,zero_add,flip,Finset.sum_neg_distrib,g]
  ring

private def coord {X : Type} [AddCommGroup X] [Module K X] (L : X →ₗ[K] K) (w : X)
    (hw : L w = 1) : (K × ↥L.ker) ≃ₗ[K] X where
  toFun z := z.1 • w + (z.2 : X)
  invFun x := (L x,⟨x + L x • w,by rw [LinearMap.mem_ker,map_add,map_smul,hw,smul_eq_mul,mul_one,k2]⟩)
  map_add' x y := by simp [add_smul,add_add_add_comm]
  map_smul' a z := by simp [smul_add,smul_smul]
  left_inv z := by
    have vz : L (z.2 : X) = 0 := z.2.2
    apply Prod.ext
    · simp [hw,vz]
    apply Subtype.ext
    simp [hw,vz]
    rw [add_right_comm,dup,zero_add]
  right_inv x := by
    change L x • w + (x + L x • w) = x
    rw [add_left_comm,dup,add_zero]

private theorem splitQuad (f : X → K) (hf : Below 3 f) (nh : ¬Below 2 f) :
    ∃ (W : Submodule K X) (e : (K × K × W) ≃ₗ[K] X) (a : X) (q : W → K),
      Below 3 q ∧ (fun z => f (e z + a)) = more q := by
  have wit : ∃ u v, diff f u v ≠ diff f u 0 := by
    by_contra! h
    apply nh
    intro u v x
    rw [diff,h u (x+v),h u x,k2]
  obtain ⟨u,v,h⟩ := wit
  obtain ⟨B,hB⟩ := linK (diff f u) (hf u)
  obtain ⟨A,hA⟩ := linK (diff f v) (hf v)
  have bv : B v = 1 := (dich (B v)).resolve_left (fun he => h (by rw [hB v,he,zero_add]))
  have au : A u = 1 := by
    have eq : ∀ x y, diff f x y + diff f x 0 = diff f y x + diff f y 0 := by
      intros x y; simp only [diff,zero_add]; rw [add_comm y x]; abel
    have c := eq u v
    rw [hB v,hA u,plusK',plusK',bv] at c
    exact c.symm
  have diag (z : X) : diff f z z = diff f z 0 := by simp [diff,dup,add_comm]
  have bu : B u = 0 := by simpa [hB u] using diag u
  have av : A v = 0 := by simpa [hA v] using diag v
  let W := (A.prod B).ker
  have rest (z : W) : A z = 0 ∧ B z = 0 := by
    have hz : (A z,B z) = (0,0) := z.2
    exact Prod.mk.inj hz
  let E : (K × K × W) ≃ₗ[K] X := {
    toFun := fun z => z.1 • u + z.2.1 • v + z.2.2.val
    invFun := fun x => (A x,B x,⟨x + (A x • u + B x • v),by
      rw [LinearMap.mem_ker]
      apply Prod.ext <;> simp [au,av,bv,bu,k2]⟩)
    map_add' := by intros x y; simp [add_smul]; abel
    map_smul' := by intros a z; simp [smul_smul,smul_add]
    left_inv := by
      intro z
      obtain ⟨ha,hb⟩ := rest z.2.2
      apply Prod.ext
      · simp [ha,au,av]
      apply Prod.ext
      · simp [hb,bv,bu]
      apply Subtype.ext
      simp only [map_add,map_smul,au,av,bv,bu,ha,hb,smul_eq_mul,mul_one,mul_zero,add_zero,zero_add]
      rw [add_right_comm,dup,zero_add]
    right_inv := by
      intro x
      change (_ + _) + (x + _) = x
      rw [add_comm x,← add_assoc,dup,zero_add] }
  let a := diff f v 0 • u + diff f u 0 • v
  let q := fun z : W => f (z.val+a)
  have fq : Below 3 q := bpull hf (fun z : W => z.val + a) (fun z => z.val)
    (by intros; simp [add_right_comm])
  have dx (z : W) : f (u+(z.val+a)) = f (z.val+a) := by
    have eq := hB (z.val+a)
    rw [diff,add_comm (z.val+a) u] at eq
    exact cancelK.mp (eq.trans (by simp [a,(rest z).2,bv,bu,k2]))
  have dy (z : W) : f (v+(z.val+a)) = f (z.val+a) := by
    have eq := hA (z.val+a)
    rw [diff,add_comm (z.val+a) v] at eq
    exact cancelK.mp (eq.trans (by simp [a,(rest z).1,au,av,k2]))
  have both (z : W) : f (u+v+(z.val+a)) = 1 + f (z.val+a) := by
    have eq := hB (v+(z.val+a))
    rw [diff,dy z,add_comm _ u,←add_assoc] at eq
    exact addK.mp (eq.trans (by simp [a,(rest z).2,bv,bu,k2,plusK']))
  refine ⟨W,E,a,q,fq,?_⟩
  funext ⟨i,j,z⟩
  change f (i • u + j • v + z.val + a) = i*j + f (z.val+a)
  rw [add_assoc (_ + _) z.val a]
  rcases dich i with rfl|rfl <;> rcases dich j with rfl|rfl <;> simp [dx,dy,both]

private theorem cardK : Fintype.card K = 2 := ZMod.card _
private theorem lowerN [Fintype X] [Fintype Y] (e : (K × Y) ≃ₗ[K] X) {n : ℕ}
    (h : Fintype.card X = 2^(n+1)) : Fintype.card Y = 2^n := by
  have he := Fintype.card_congr e.toEquiv
  rw [Fintype.card_prod,cardK,h,pow_succ,mul_comm] at he
  exact Nat.mul_right_cancel (by decide : 0 < 2) he
private theorem ballDim [Fintype X] (n d : ℕ) (h : Fintype.card X = 2^n) :
    Fintype.card (Ball X d) = 2^vol n d := by
  induction n generalizing X d with
  | zero =>
    have sub : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp (by simpa using h.le)
    cases d with
    | zero =>
      rw [show 2^vol 0 0 = 1 by simp [vol],Fintype.card_eq_one_iff]
      exact ⟨⟨_,bzero 0⟩,fun f => Subtype.ext (funext f.2)⟩
    | succ t =>
      let E : Ball X (t+1) ≃ K := {
        toFun := fun f => f.1 0
        invFun := fun c => ⟨_,bconstant t c⟩
        left_inv := by intro q; apply Subtype.ext; funext y; exact congrArg q.1 (Subsingleton.elim 0 y)
        right_inv := fun _ => rfl }
      rw [Fintype.card_congr E,cardK]; simp [vol]
  | succ n ih =>
    have hn : finrank K X = n+1 := by
      apply Nat.pow_right_injective (by decide : 2 ≤ 2)
      simpa only [cardK, h] using (Module.card_eq_pow_finrank (K:=K) (V:=X)).symm
    let basis := Module.finBasisOfFinrankEq K X hn
    let L : X →ₗ[K] K := basis.coord 0
    have e := coord L (basis 0) (by simp [L])
    let Y := ↥L.ker
    have he := lowerN e h
    let E : Ball X d ≃ Ball (K × Y) d := {
      toFun := fun f => ⟨_,bpull f.2 e e (map_add e)⟩
      invFun := fun f => ⟨_,bpull f.2 e.symm e.symm (map_add e.symm)⟩
      left_inv := by intro u; apply Subtype.ext; funext x; exact congrArg u.1 (e.apply_symm_apply x)
      right_inv := by intro u; apply Subtype.ext; funext x; exact congrArg u.1 (e.symm_apply_apply x) }
    rw [Fintype.card_congr E,Fintype.card_congr (splitE Y d),Fintype.card_prod,vol,pow_add]
    have p := ih d he
    have q := ih (d-1) he
    simp only [← Nat.card_eq_fintype_card] at p q ⊢
    exact congrArg₂ (· * ·) p q

private def firstFree (X : Type) [AddCommGroup X] (d : ℕ) :
    Anns (fun z : K × X => z.1) d ≃ Ball X (d-1) where
  toFun h := ⟨slope h.1,at1 h.2.1⟩
  invFun h := ⟨fun z => (1+z.1)*h.1 z.2,
    btrim (a:=1) (badd (bconstant 1 1) (blinear _ (by intros; rfl))) (project h.2),by
      rintro ⟨x,y⟩;rcases dich x with rfl|rfl <;> simp [k2]⟩
  left_inv h := by
    apply Subtype.ext
    funext ⟨x,y⟩
    have k : h.val (1,y) = 0 := by simpa using h.2.2 (1,y)
    rcases dich x with rfl|rfl <;> simp [slope,k,k2]
  right_inv h := by apply Subtype.ext;funext x;simp [slope,k2]

private theorem baseRad [Fintype X] (hf : Below 2 f) :
    Fintype.card (Rad f) = Fintype.card X := by
  let E : Rad f ≃ X := {
    toFun := Subtype.val
    invFun := fun u => ⟨u,fun x y => (bf1 (hf u) x).trans (bf1 (hf u) y).symm⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact Fintype.card_congr E

private theorem biaff [Fintype X] [Fintype Y] (e : Y ≃ₗ[K] X) (a : X) (f : X → K) :
    bias (fun z => f (e z+a)) = bias f := Fintype.sum_equiv (affine e a) _ _ (fun x => rfl)

private theorem baseAns [Fintype X] (f : X → K) (hf : Below 2 f) (n : ℕ)
    (hn : Fintype.card X = 2^n) :
    ∃ c : Option K, (c = none → 0 < n) ∧ bias f = signCode c * 2^n ∧
      ∀ d, Fintype.card (Anns f d) = 2^(value n c 0 d) := by
  obtain ⟨L,h⟩ := linK _ hf
  by_cases ht : ∀ x, L x = 0
  · have hc : ∀ x, f x = f 0 := fun x => by rw [h x,ht,zero_add]
    refine ⟨some (f 0),by simp,?_,fun d => ?_⟩
    · unfold bias
      simp only [hc,signCode,Finset.sum_const,card_univ,hn,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      rw [mul_comm]
    · rcases dich (f 0) with hz|hz
      · let E : Anns f d ≃ Ball X d := {
          toFun := fun g => ⟨g.val,g.2.1⟩
          invFun := fun g => ⟨g.val,g.2,by intro x;rw [hc x,hz,zero_mul]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
        rw [Fintype.card_congr E,ballDim n d hn];simp [value,hz]
      · simp only [value,hz,one_ne_zero,ite_false,pow_zero,Fintype.card_eq_one_iff]
        refine ⟨⟨_,bzero _,fun x => mul_zero _⟩,fun z => Subtype.ext ?_⟩
        funext x; simpa only [hc x,hz,one_mul] using z.2.2 x
  · obtain ⟨u,hu⟩ := not_forall.mp ht
    let e := coord L u ((dich (L u)).resolve_left hu)
    let a := f 0 • u
    have cU : L u = 1 := (dich _).resolve_left hu
    have hc : (fun z => f (e z + a)) = (fun z : K × ↥L.ker => z.1) := by
      funext z
      have hz : L z.2.val = 0 := z.2.2
      rw [h (e z+a)]
      change L (z.1 • u + z.2.val + f 0 • u) + f 0 = z.1
      simp [hz,cU,plusK']
    have pos : n > 0 := by
      have he := Fintype.card_congr e.toEquiv
      rw [Fintype.card_prod,cardK,hn] at he
      have hy := Fintype.card_pos (α:=↥L.ker)
      by_contra! heq
      rw [show n=0 by omega,pow_zero] at he;omega
    refine ⟨none,fun _ => pos,?_,fun d => ?_⟩
    · rw [← biaff e a f,hc]
      simp [bias,Fintype.sum_prod_type,sumK,signCode]
    obtain ⟨E⟩ := moved e a f d
    have hW := lowerN (n:=n-1) e (by rwa [Nat.sub_add_cancel pos])
    rw [Fintype.card_congr E,hc,Fintype.card_congr (firstFree _ d),value]
    have hw := ballDim _ (d-1) hW
    simp only [← Nat.card_eq_fintype_card] at hw ⊢
    exact hw

private theorem classify [Fintype X] (n : ℕ) (hn : Fintype.card X = 2^n) (q : X → K)
    (hq : Below 3 q) :
    ∃ r t : ℕ, ∃ c : Option K, n = 2*r+t ∧ (c=none → 0<t) ∧
    Fintype.card (Rad q) = 2^t ∧ bias q = signCode c * 2^(r+t) ∧
    ∀ d, Fintype.card (Anns q d) = 2^(value t c r d) := by
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases aff : Below 2 q
    · obtain ⟨c,hc,hb,ha⟩ := baseAns q aff n hn
      exact ⟨0,n,c,by simp,hc,(baseRad aff).trans hn,by simpa using hb,ha⟩
    obtain ⟨W,e,a,g,hg,form⟩ := splitQuad q hq aff
    let m := finrank K W
    have hw : Fintype.card W = 2^m := by
      simpa only [cardK] using (Module.card_eq_pow_finrank (K:=K) (V:=W))
    have ed : m+2=n := by
      have cr := Fintype.card_congr e.toEquiv
      rw [Fintype.card_prod,Fintype.card_prod,cardK,hw,hn] at cr
      apply Nat.pow_right_injective (by decide : 2 ≤ 2)
      change 2^(m+2) = 2^n
      rw [pow_add,← cr]; ring
    obtain ⟨r,t,c,hwrt,hc,hr,hb,ha⟩ := ih m (by omega) hw g hg
    refine ⟨r+1,t,c,by omega,hc,?_,?_,fun d => ?_⟩
    · rw [← Fintype.card_congr (radEquiv e a q),form,Fintype.card_congr (radReduction g),hr]
    · rw [←biaff e a q,form,biasPair,hb,show r+1+t=r+t+1 by omega,pow_succ];ring
    · obtain ⟨E⟩ := moved e a q d
      rw [Fintype.card_congr E,form,Fintype.card_congr (hyper g hg d),Fintype.card_prod,
        Fintype.card_prod]
      have p := ballDim m (d-2) hw
      have v := ha (d-1)
      simp only [← Nat.card_eq_fintype_card] at p v ⊢
      rw [p,v,hwrt,value,two_mul (value t c r (d-1)),pow_add,pow_add]
      ring

end
end QFilter

theorem solution : QFilter.Classification := by
  intro X _ _ _ n hn q hq
  exact QFilter.classify n hn q hq
