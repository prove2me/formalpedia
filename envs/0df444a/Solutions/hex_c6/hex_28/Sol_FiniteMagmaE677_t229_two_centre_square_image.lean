-- Prove2me | solution 1 for FiniteMagmaE677.t229_two_centre_square_image
-- status  : ACCEPTED   (prove)
-- author  : @omegaestable
-- created : 2026-11-29T04:49:46.113131+00:00
-- url     : https://prove2.me/submissions/15008622-f83c-4b96-a08e-3cffce740ac3

import Definitions.hex_28.hex_99.Def_E677TheoremSeries
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

universe u v

namespace T229

open FiniteMagmaE677 E677TheoremSeries
open Function

private def product {A : Type u} {B : Type v}
    (f : A → A → A) (g : B → B → B) (x y : A × B) : A × B :=
  (f x.1 y.1, g x.2 y.2)

private theorem product_law {A : Type u} {B : Type v}
    {f : A → A → A} {g : B → B → B} (hf : E677 f) (hg : E677 g) :
    E677 (product f g) := fun x y => Prod.ext (hf x.1 y.1) (hg x.2 y.2)

private theorem product_latin {A : Type u} {B : Type v}
    {f : A → A → A} {g : B → B → B} (hf : Latin f) (hg : Latin g) :
    Latin (product f g) :=
  ⟨fun a => (hf.1 a.1).prodMap (hg.1 a.2), fun b => (hf.2 b.1).prodMap (hg.2 b.2)⟩

private def transport {A : Type u} {B : Type v} (e : A ≃ B) (f : A → A → A)
    (x y : B) : B := e (f (e.symm x) (e.symm y))

private theorem transport_law {A : Type u} {B : Type v} (e : A ≃ B)
    {f : A → A → A} (hf : E677 f) : E677 (transport e f) := by
  intro x y
  simpa only [transport, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using
    congrArg e (hf (e.symm x) (e.symm y))

private theorem transport_latin {A : Type u} {B : Type v} (e : A ≃ B)
    {f : A → A → A} (hf : Latin f) : Latin (transport e f) := by
  exact ⟨fun a => e.bijective.comp ((hf.1 (e.symm a)).comp e.symm.bijective),
    fun b => e.bijective.comp ((hf.2 (e.symm b)).comp e.symm.bijective)⟩

private theorem row_inj {A : Type u} [Finite A] {f : A → A → A} (hf : E677 f)
    (a : A) : Injective (f a) :=
  (Finite.injective_iff_surjective).2 fun x => ⟨_, (hf x a).symm⟩

private theorem latin_of_right {A : Type u} [Finite A] {f : A → A → A}
    (hf : E677 f) (hr : ∀ y, Injective (fun x => f x y)) : Latin f :=
  ⟨fun x => ⟨row_inj hf x, Finite.surjective_of_injective (row_inj hf x)⟩,
    fun y => ⟨hr y, Finite.surjective_of_injective (hr y)⟩⟩

private theorem good_of_latin {A : Type u} {f : A → A → A}
    (hf : E677 f) (hl : Latin f) (x : A) : GoodAt f x := by
  obtain ⟨a, ha⟩ := (hl.2 x).2 x
  change f a x = x at ha
  have hh := hf x a
  rw [ha] at hh
  have h1 : f x (f x a) = x := (hl.1 a).1 (hh.symm.trans ha.symm)
  have h2 := (hl.1 x).1 ((hl.1 x).1 (h1.trans (hf x x)))
  change f (f (f x x) x) x = x
  rwa [h2] at ha

private abbrev Vec (R : Type u) := R × R × R × R

-- The companion map of X^4 - X^3 + X^2 - X + 1.
private def twist {R : Type u} [Ring R] (x : Vec R) : Vec R :=
  (-x.2.2.2, x.1 + x.2.2.2, x.2.1 - x.2.2.2, x.2.2.1 + x.2.2.2)

private def baseline {R : Type u} [Ring R] (x y : Vec R) : Vec R :=
  x + twist (y - x)

private theorem baseline_law {R : Type u} [CommRing R] : E677 (baseline (R := R)) := by
  rintro ⟨a, b, c, d⟩ ⟨e, f, g, h⟩
  simp [baseline, twist, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

private theorem baseline_idem {R : Type u} [Ring R] (x : Vec R) : baseline x x = x := by
  simp [baseline, twist]

private theorem baseline_shift {R : Type u} [CommRing R] (i x y : Vec R) :
    baseline (i + x) (i + y) = i + baseline x y := by
  simp [baseline, add_sub_add_left_eq_sub, add_assoc]

private theorem baseline_right {R : Type u} [CommRing R] (y : Vec R) :
    Injective (fun x => baseline x y) := by
  rintro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ h
  simp [baseline, twist, Prod.mk.injEq] at h ⊢
  rcases h with ⟨h0,h1,h2,h3⟩
  exact ⟨by linear_combination -h1 - h2 - h3, by linear_combination h0 + h1,
    by linear_combination -h3, by linear_combination h0 + h1 + h2 + h3⟩

private theorem baseline_latin {R : Type u} [CommRing R] [Finite R] :
    Latin (baseline (R := R)) := latin_of_right baseline_law baseline_right

private abbrev Tag := Fin 6 → ZMod 7
private abbrev TagNZ := {t : Tag // t ≠ 0}

private def tagOp (x y : Tag) : Tag := fun i => 4 * x i + 3 * y i

private lemma tagScalar :
    ∀ x y : ZMod 7,
      let f := fun a b : ZMod 7 => 4 * a + 3 * b
      let z := f y x
      let w := f z y
      let q := f x w
      f y q = x ∧
        (z = 0 ∧ y = 0 → x = 0) ∧
        (x = 0 ∧ w = 0 → y = 0) ∧
        (y = 0 ∧ q = 0 → x = 0) := by
  decide +kernel

private theorem tag_law : E677 tagOp := by
  intro x y
  funext i
  exact (tagScalar (x i) (y i)).1.symm

private theorem tag_off (x y : Tag) (h : ¬ (x = 0 ∧ y = 0)) :
    let z := tagOp y x
    let w := tagOp z y
    let q := tagOp x w
    ¬ (z = 0 ∧ y = 0) ∧ ¬ (x = 0 ∧ w = 0) ∧ ¬ (y = 0 ∧ q = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hz, hy⟩
    exact h ⟨funext (fun i => (tagScalar (x i) (y i)).2.1
      ⟨congrFun hz i, congrFun hy i⟩), hy⟩
  · rintro ⟨hx, hw⟩
    exact h ⟨hx, funext (fun i => (tagScalar (x i) (y i)).2.2.1
      ⟨congrFun hx i, congrFun hw i⟩)⟩
  · rintro ⟨hy, hq⟩
    exact h ⟨funext (fun i => (tagScalar (x i) (y i)).2.2.2
      ⟨congrFun hy i, congrFun hq i⟩), hy⟩

private lemma tagScalar_diag (x : ZMod 7) : 4 * x + 3 * x = 0 :=
  (show ∀ x : ZMod 7, 4 * x + 3 * x = 0 by decide +kernel) x

private lemma tagScalar_right_inj : ∀ x y b : ZMod 7,
    4 * x + 3 * b = 4 * y + 3 * b → x = y := by
  decide +kernel

private theorem tag_diag (x : Tag) : tagOp x x = 0 :=
  funext fun i => tagScalar_diag (x i)

private theorem tag_right (a : Tag) :
    Injective (fun x => tagOp x a) :=
  fun _ _ h => funext fun i => tagScalar_right_inj _ _ _ (congrFun h i)

private theorem tag_right_zero {x : Tag} (hx : x ≠ 0) : tagOp x 0 ≠ 0 := by
  intro h
  exact hx (tag_right 0 (h.trans (tag_diag 0).symm))

private theorem tag_left_zero {x : Tag} (hx : x ≠ 0) : tagOp 0 x ≠ 0 := by
  intro h
  exact hx ((row_inj tag_law 0) (h.trans (tag_diag 0).symm))

private def tagOne : Tag := fun _ => 1

private theorem tagOne_ne : tagOne ≠ 0 := by
  intro h
  exact (by decide : (1 : ZMod 7) ≠ 0) (congrFun h 0)

private def small9 (x y : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
  (x.1 + y.2, x.2 + y.1 + y.2)

private theorem small9_law : E677 small9 := by
  unfold E677
  decide +kernel

private theorem small9_right : ∀ z, Injective (fun x => small9 x z) := by
  intro z x y h
  exact Prod.ext (add_right_cancel (congrArg Prod.fst h))
    (add_right_cancel (add_right_cancel (congrArg Prod.snd h)))

private def affine {R : Type u} [Ring R] (a b x y : R) : R := a*x + b*y

private theorem affine_law {R : Type u} [CommRing R] (a b : R)
    (h1 : a*b*(1+b^2) = 1) (h2 : a + a^2*b^2 + b^3 = 0) :
    E677 (affine a b) := by
  intro x y
  dsimp [affine]
  linear_combination -x*h1 - y*h2

private def small19 : ZMod 19 → ZMod 19 → ZMod 19 := affine 7 3
private def small43 : ZMod 43 → ZMod 43 → ZMod 43 := affine 36 14
private theorem small19_law : E677 small19 := affine_law 7 3 (by decide) (by decide)
private theorem small43_law : E677 small43 := affine_law 36 14 (by decide) (by decide)

private theorem small19_right : ∀ z, Injective (fun x => small19 x z) := by
  intro z x y h
  change (7 : ZMod 19)*x + 3*z = 7*y + 3*z at h
  have hh : (7 : ZMod 19)*x = 7*y := add_right_cancel h
  have hh' := congrArg (fun t : ZMod 19 => 11*t) hh
  simpa only [← mul_assoc, (by decide : (11*7 : ZMod 19) = 1), one_mul] using hh'

private theorem small43_right : ∀ z, Injective (fun x => small43 x z) := by
  intro z x y h
  change (36 : ZMod 43)*x + 14*z = 36*y + 14*z at h
  have hh : (36 : ZMod 43)*x = 36*y := add_right_cancel h
  have hh' := congrArg (fun t : ZMod 43 => 6*t) hh
  simpa only [← mul_assoc, (by decide : (6*36 : ZMod 43) = 1), one_mul] using hh'

private abbrev TagModel := Vec (ZMod 2) × (ZMod 3 × ZMod 3) × ZMod 19 × ZMod 43

private noncomputable def tagModelEquiv : TagModel ≃ TagNZ :=
  Fintype.equivOfCardEq (by
    have h := Fintype.card_subtype_compl (p := fun x : Tag => x = 0)
    have h1 : Fintype.card {x : Tag // x = 0} = 1 := by
      exact Fintype.card_unique
    change Fintype.card TagNZ = Fintype.card Tag - _ at h
    rw [h, h1]
    norm_num [Fintype.card_prod, Fintype.card_fun, ZMod.card])

private noncomputable def nzOp : TagNZ → TagNZ → TagNZ :=
  transport tagModelEquiv (product baseline (product small9 (product small19 small43)))

private theorem nz_law : E677 nzOp :=
  transport_law _ (product_law baseline_law
    (product_law small9_law (product_law small19_law small43_law)))

private theorem nz_latin : Latin nzOp :=
  transport_latin _ (product_latin baseline_latin
    (product_latin (latin_of_right small9_law small9_right)
      (product_latin (latin_of_right small19_law small19_right)
        (latin_of_right small43_law small43_right))))

private abbrev Z (n : ℕ) := Vec (ZMod n)
private abbrev Private (n : ℕ) := Z n × TagNZ
private abbrev Host (n : ℕ) := Z n ⊕ (Z n × Private n)

private noncomputable def slice {n : ℕ} (A : Z n → Z n → Z n)
    (x y : Z n × Tag) : Z n × Tag := by
  classical
  exact if x.2 = 0 ∧ y.2 = 0 then (baseline x.1 y.1, 0)
    else product A tagOp x y

private theorem slice_pp {n : ℕ} :
    slice (baseline (R := ZMod n)) = product baseline tagOp := by
  classical
  funext x y
  by_cases h : x.2 = 0 ∧ y.2 = 0
  · simp [slice, h, product, tag_diag]
  · simp [slice, h]

private theorem slice_law {n : ℕ} {A : Z n → Z n → Z n} (hA : E677 A) :
    E677 (slice A) := by
  classical
  intro x y
  by_cases h : x.2 = 0 ∧ y.2 = 0
  · rcases x with ⟨a,x⟩
    rcases y with ⟨b,y⟩
    obtain ⟨rfl,rfl⟩ := h
    simpa [slice] using
      congrArg (fun z : Z n => (z, (0 : Tag))) (baseline_law (R := ZMod n) a b)
  · have h' : ¬ (y.2 = 0 ∧ x.2 = 0) := fun hp => h hp.symm
    obtain ⟨h1,h2,h3⟩ := tag_off x.2 y.2 h
    simpa only [slice, if_neg h', if_neg h1, if_neg h2, if_neg h3, product] using
      (product_law hA tag_law) x y

private theorem slice_diag {n : ℕ} (A : Z n → Z n → Z n)
    (a : Z n) (t : Tag) (ht : t ≠ 0) : slice A (a,t) (a,t) = (A a a, 0) := by
  classical
  simp [slice, ht, product, tag_diag]

private noncomputable def put {n : ℕ} (i : Z n) (x : Z n × Tag) : Host n := by
  classical
  exact if h : x.2 = 0 then Sum.inl (i + x.1) else Sum.inr (i,x.1,⟨x.2,h⟩)

private theorem put_inj {n : ℕ} (i : Z n) : Injective (put i) := by
  classical
  rintro ⟨a,t⟩ ⟨b,u⟩ h
  by_cases ht : t = 0 <;> by_cases hu : u = 0
  · subst t; subst u
    simpa [put] using h
  · simp [put, ht, hu] at h
  · simp [put, ht, hu] at h
  · simpa [put, ht, hu] using h

private noncomputable def mixed {n : ℕ} (A : Z n → Z n → Z n) :
    Host n → Host n → Host n := by
  classical
  exact fun x y => match x,y with
    | .inl a, .inl b => .inl (baseline a b)
    | .inl a, .inr (j,b,u) => put j (slice A (a - j,0) (b,u))
    | .inr (i,a,t), .inl b => put i (slice A (a,t) (b-i,0))
    | .inr (i,a,t), .inr (j,b,u) =>
        if i = j then put i (slice A (a,t) (b,u))
        else .inr (baseline i j, product baseline nzOp (a,t) (b,u))

private theorem put_hom {n : ℕ} (A : Z n → Z n → Z n) (i : Z n)
    (x y : Z n × Tag) :
    mixed A (put i x) (put i y) = put i (slice A x y) := by
  classical
  rcases x with ⟨a,t⟩
  rcases y with ⟨b,u⟩
  by_cases ht : t = 0 <;> by_cases hu : u = 0
  · subst t; subst u
    simp [put, mixed, slice, baseline_shift]
  · simp [put, ht, hu, mixed, add_sub_cancel_left]
  · simp [put, ht, hu, mixed, add_sub_cancel_left]
  · simp [put, ht, hu, mixed]

private def rel {n : ℕ} (i : Z n) : Host n → Z n
  | .inl _ => i
  | .inr a => a.1

private theorem rel_put {n : ℕ} (i : Z n) (x : Z n × Tag) : rel i (put i x) = i := by
  classical
  by_cases h : x.2 = 0 <;> simp [put, rel, h]

private theorem put_range {n : ℕ} {i : Z n} {x : Host n} (h : rel i x = i) :
    ∃ a, put i a = x := by
  classical
  rcases x with a | ⟨j,a,t⟩
  · exact ⟨(a-i,0), by simp [put, add_comm i]⟩
  · change j = i at h
    subst j
    exact ⟨(a,t), by simp [put, t.property]⟩

private theorem mixed_cross {n : ℕ} (A : Z n → Z n → Z n)
    {i j : Z n} (a b : Private n) (h : i ≠ j) :
    mixed A (.inr (i,a)) (.inr (j,b)) =
      .inr (baseline i j, product baseline nzOp a b) := by
  rcases a with ⟨a,t⟩; rcases b with ⟨b,u⟩
  simp [mixed,h]

private theorem distinct_lookups {A : Type u} {q : A → A → A}
    (hl : Latin q) (hi : Idempotent q) (he : E677 q)
    (x y : A) (h : y ≠ x) :
    q y x ≠ y ∧ x ≠ q (q y x) y ∧ y ≠ q x (q (q y x) y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hh
    exact h ((hl.1 y).1 ((hi y).trans hh.symm))
  · intro hh
    have hh' := he x y
    rw [← hh, hi x] at hh'
    have hxy := (hl.2 x).1 (hh'.symm.trans (hi x).symm)
    exact h hxy
  · intro hh
    exact h ((hi y).symm.trans (congrArg (q y) hh |>.trans (he x y).symm))

private theorem mixed_law {n : ℕ} [NeZero n] {A : Z n → Z n → Z n}
    (hA : E677 A) : E677 (mixed A) := by
  intro x y
  have local_law (i : Z n) (a b : Z n × Tag) :
      put i a = mixed A (put i b)
        (mixed A (put i a) (mixed A (mixed A (put i b) (put i a)) (put i b))) := by
    repeat rw [put_hom]
    exact congrArg (put i) (slice_law hA a b)
  rcases x with x | ⟨i,a⟩ <;> rcases y with y | ⟨j,b⟩
  · obtain ⟨a,ha⟩ := put_range (i := (0 : Z n)) (x := .inl x) rfl
    obtain ⟨b,hb⟩ := put_range (i := (0 : Z n)) (x := .inl y) rfl
    simpa only [ha,hb] using local_law 0 a b
  · obtain ⟨a,ha⟩ := put_range (i := j) (x := .inl x) rfl
    obtain ⟨c,hc⟩ := put_range (i := j) (x := .inr (j,b)) rfl
    simpa only [ha,hc] using local_law j a c
  · obtain ⟨c,hc⟩ := put_range (i := i) (x := .inr (i,a)) rfl
    obtain ⟨b,hb⟩ := put_range (i := i) (x := .inl y) rfl
    simpa only [hc,hb] using local_law i c b
  · by_cases h : j = i
    · subst j
      obtain ⟨c,hc⟩ := put_range (i := i) (x := .inr (i,a)) rfl
      obtain ⟨d,hd⟩ := put_range (i := i) (x := .inr (i,b)) rfl
      simpa only [hc,hd] using local_law i c d
    · obtain ⟨h1,h2,h3⟩ :=
        distinct_lookups baseline_latin baseline_idem baseline_law i j h
      rw [mixed_cross _ _ _ h, mixed_cross _ _ _ h1, mixed_cross _ _ _ h2,
        mixed_cross _ _ _ h3]
      exact congrArg Sum.inr ((product_law baseline_law
        (product_law baseline_law nz_law)) (i,a) (j,b))

private def index {n : ℕ} : Host n → Option (Z n)
  | .inl _ => none
  | .inr z => some z.1

private theorem zero_index {n : ℕ} (A : Z n → Z n → Z n) (x : Host n) (z : Z n) :
    index (mixed A x (.inl z)) = index x := by
  classical
  rcases x with x | ⟨i,a,t⟩
  · rfl
  · simp [mixed, slice, put, index, product, t.property, tag_right_zero]

private theorem private_rel {n : ℕ} (A : Z n → Z n → Z n)
    (x : Host n) (i : Z n) (z : Private n) :
    rel i (mixed A x (.inr (i,z))) = baseline (rel i x) i := by
  rcases z with ⟨b,u⟩
  rcases x with x | ⟨j,a,t⟩
  · change rel i (put i (slice A (x-i,0) (b,u))) = baseline i i
    rw [rel_put, baseline_idem]
  · by_cases h : j = i
    · subst j
      simp only [mixed, if_true]
      change rel i (put i (slice A (a,t) (b,u))) = baseline i i
      rw [rel_put, baseline_idem]
    · rw [mixed_cross _ _ _ h]
      rfl

private theorem mixed_latin {n : ℕ} [NeZero n] :
    Latin (mixed (baseline (R := ZMod n))) := by
  let D := baseline (R := ZMod n)
  have hD : Latin D := baseline_latin
  have hs : Latin (slice D) := by
    rw [slice_pp]
    exact product_latin hD (latin_of_right tag_law tag_right)
  apply latin_of_right (mixed_law baseline_law)
  intro z x y hxy
  change mixed D x z = mixed D y z at hxy
  have same_slice (i : Z n) (hx : rel i x = i) (hy : rel i y = i)
      (hz : rel i z = i) : x = y := by
    obtain ⟨a,rfl⟩ := put_range hx
    obtain ⟨b,rfl⟩ := put_range hy
    obtain ⟨c,rfl⟩ := put_range hz
    rw [put_hom, put_hom] at hxy
    exact congrArg (put i) ((hs.2 c).1 (put_inj i hxy))
  rcases z with z | ⟨i,b⟩
  · have hIdx := congrArg index hxy
    rw [zero_index,zero_index] at hIdx
    rcases x with x | ⟨j,a⟩ <;> rcases y with y | ⟨k,c⟩
    · exact same_slice 0 rfl rfl rfl
    · cases hIdx
    · cases hIdx
    · have h : j = k := Option.some.inj hIdx
      subst k
      exact same_slice j rfl rfl rfl
  · have hIdx := congrArg (rel i) hxy
    rw [private_rel,private_rel] at hIdx
    have hIdx' := (hD.2 i).1 hIdx
    by_cases h : rel i x = i
    · exact same_slice i h (hIdx'.symm.trans h) rfl
    · have hy : rel i y ≠ i := fun hh => h (hIdx'.trans hh)
      rcases x with x | ⟨j,a⟩
      · exact (h rfl).elim
      rcases y with y | ⟨k,c⟩
      · exact (hy rfl).elim
      have hjk : j = k := hIdx'
      subst k
      change j ≠ i at h
      rw [mixed_cross _ _ _ h, mixed_cross _ _ _ h] at hxy
      have hab : product D nzOp a b = product D nzOp c b :=
        congrArg Prod.snd (Sum.inr.inj hxy)
      exact congrArg (fun a => Sum.inr (j,a)) ((product_latin hD nz_latin).2 b |>.1 hab)

private theorem mixed_square {n : ℕ} (A : Z n → Z n → Z n)
    (x : Host n) :
    mixed A x x = Sum.inl (match x with
      | .inl a => a
      | .inr (i,a,_) => i + A a a) := by
  classical
  rcases x with a | ⟨i,a,t⟩
  · simp [mixed, baseline_idem]
  · simpa [mixed,put] using congrArg (put i) (slice_diag A a t t.property)

private def relabel {n : ℕ} (A : Z n → Z n → Z n) : Host n ≃ Host n where
  toFun
    | .inl a => .inl a
    | .inr (i,a,t) => .inr (i + (A a a - a),a,t)
  invFun
    | .inl a => .inl a
    | .inr (i,a,t) => .inr (i - (A a a - a),a,t)
  left_inv := by rintro (a | ⟨i,a,t⟩) <;> simp
  right_inv := by rintro (a | ⟨i,a,t⟩) <;> simp

private noncomputable def plus {n : ℕ} (A : Z n → Z n → Z n) : Host n → Host n → Host n :=
  transport (relabel A).symm (mixed baseline)

private theorem same_square {n : ℕ} (A : Z n → Z n → Z n) :
    SameSquares (mixed A) (plus A) := by
  intro x
  rw [mixed_square]
  change _ = (relabel A).symm (mixed baseline (relabel A x) (relabel A x))
  rw [mixed_square]
  rcases x with a | ⟨i,a,t⟩
  · rfl
  · simp [relabel, baseline_idem, add_assoc, sub_add_cancel]

private noncomputable def marked {n : ℕ} (a : Z n) : Host n := put 0 (a,tagOne)

private theorem marked_bad {n : ℕ} {A : Z n → Z n → Z n} {a : Z n}
    (h : BadAt A a) : BadAt (mixed A) (marked a) := by
  classical
  intro hg
  unfold GoodAt marked at hg
  repeat rw [put_hom] at hg
  have hh : slice A (slice A (slice A (a,tagOne) (a,tagOne)) (a,tagOne))
      (a,tagOne) = (a,tagOne) := put_inj 0 hg
  rw [slice_diag A a tagOne tagOne_ne] at hh
  have hn := tag_left_zero tagOne_ne
  apply h
  simpa only [GoodAt, slice, Prod.snd, Prod.fst, not_false_eq_true,
    tagOne_ne, and_false, false_and, if_false, product, hn] using congrArg Prod.fst hh

private theorem centre_pair {n : ℕ} [NeZero n] (A : Z n → Z n → Z n) (a : Z n)
    (he : E677 A) (hb : BadAt A a) :
    ∃ (D : Bool → Host n → Host n → Host n) (p g : Host n),
      (∀ i, E677 (D i)) ∧ Latin (D true) ∧
      (∀ i, SameSquares (D false) (D i)) ∧
      (∀ i, SameProductsOfSquares (D false) (D i)) ∧
      (∀ i, GoodAt (D i) p ↔ i = true) ∧ (∀ i, GoodAt (D i) g) := by
  let D (i : Bool) := if i then plus A else mixed A
  have hm := mixed_law he
  have hp : E677 (plus A) := transport_law _ (mixed_law baseline_law)
  have hl : Latin (plus A) := transport_latin _ mixed_latin
  refine ⟨D,marked a,Sum.inl 0,?_,hl,?_,?_,?_,?_⟩
  · intro i
    cases i
    · exact hm
    · exact hp
  · intro i
    cases i
    · intro x
      rfl
    · exact same_square A
  · intro i x y
    cases i
    · rfl
    · change mixed A (mixed A x x) (mixed A y y) =
        plus A (plus A x x) (plus A y y)
      rw [← same_square A x, ← same_square A y, mixed_square, mixed_square]
      rfl
  · intro i
    cases i
    · exact ⟨fun h => (marked_bad hb h).elim, fun h => by cases h⟩
    · exact ⟨fun _ => rfl, fun _ => good_of_latin hp hl _⟩
  · intro i
    cases i
    · change mixed A (mixed A (mixed A (.inl 0) (.inl 0)) (.inl 0)) (.inl 0) =
        Sum.inl 0
      simp [mixed, baseline_idem]
    · exact good_of_latin hp hl _

end T229

open FiniteMagmaE677 E677TheoremSeries

theorem solution {α : Type u} [Fintype α] [Nonempty α]
    (op : α → α → α) (bad : α) (h : E677 op) : T229Conclusion.{u,v} op bad := by
  classical
  intro hb
  let n := Fintype.card α
  let _ : NeZero n := ⟨Nat.ne_of_gt Fintype.card_pos⟩
  let e : α ≃ ZMod n := Fintype.equivOfCardEq (by rw [ZMod.card])
  let f := T229.transport e op
  let a := e bad
  have hf : E677 f := T229.transport_law e h
  have hb' : BadAt f a := by
    intro hh
    apply hb
    exact e.injective (by simpa [GoodAt, f, a, T229.transport] using hh)
  let A := T229.product f (T229.product f (T229.product f f))
  let b : T229.Z n := (a,a,a,a)
  have hA : E677 A := T229.product_law hf (T229.product_law hf (T229.product_law hf hf))
  have hB : BadAt A b := fun hh => hb' (congrArg Prod.fst hh)
  obtain ⟨D,p,g,hD,hL,hS,hSS,hp,hg⟩ := T229.centre_pair A b hA hB
  let β := ULift.{v} (T229.Host n × T229.Host n)
  let e' : (T229.Host n × T229.Host n) ≃ β := Equiv.ulift.symm
  let ops := fun i j => T229.transport e' (T229.product (D i) (D j))
  refine ⟨β, inferInstance, ⟨⟨(p,g)⟩⟩, ops,⟨(p,g)⟩,⟨(g,p)⟩,?_,?_,?_,?_,?_,
    T229.transport_latin e' (T229.product_latin hL hL)⟩
  · intro i j
    exact T229.transport_law e' (T229.product_law (hD i) (hD j))
  · intro i j x
    exact congrArg ULift.up (Prod.ext (hS i x.down.1) (hS j x.down.2))
  · intro i j x y
    exact congrArg ULift.up (Prod.ext (hSS i x.down.1 y.down.1) (hSS j x.down.2 y.down.2))
  · intro i j
    exact ⟨fun h => (hp i).1 (congrArg (fun x : β => x.down.1) h),
      fun h => congrArg ULift.up (Prod.ext ((hp i).2 h) (hg j))⟩
  · intro i j
    exact ⟨fun h => (hp j).1 (congrArg (fun x : β => x.down.2) h),
      fun h => congrArg ULift.up (Prod.ext (hg i) ((hp j).2 h))⟩

#print axioms solution
