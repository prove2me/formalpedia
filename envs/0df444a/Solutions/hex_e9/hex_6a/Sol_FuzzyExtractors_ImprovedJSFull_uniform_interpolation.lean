-- Prove2me | solution 1 for FuzzyExtractors.ImprovedJSFull.uniform_interpolation
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T04:49:49.356344+00:00
-- url     : https://prove2.me/submissions/8b6d913f-7fc1-4709-91e6-d714a477a276

import Mathlib
import Definitions.hex_04.hex_1b.Def_FuzzyExtractors_ImprovedJSFull_Uniform
import Theorems.hex_65.hex_42.Thm_FuzzyExtractors_ImprovedJSFull_uniform_arithmetic
set_option autoImplicit false
namespace FuzzyExtractors.ImprovedJSFull.Uniform
open Turing.MultiTapeTM Polynomial
section
variable {A B C : Format}
open ComputableTidilyInPolyTime

lemma EId (A : Format) : Eff A A (fun _ a => a) := ⟨_,snd _ _,fun _ _ => rfl⟩

lemma Eff.comp {g : ∀ w, B.val w → C.val w} {f : ∀ w, A.val w → B.val w}
    (hg : Eff B C g) (hf : Eff A B f) :
    Eff A C (fun w a => g w (f w a)) := by
  obtain ⟨g',hg',he⟩ := hg
  obtain ⟨f',hf',hf⟩ := hf
  refine ⟨_,hg'.comp ((fst _ _).prod hf'),fun w a => ?_⟩
  simp [Function.comp,hf,he]

lemma Eff.pair {f : ∀ w, A.val w → B.val w} {g : ∀ w, A.val w → C.val w}
    (hf : Eff A B f) (hg : Eff A C g) : Eff A (B ⊗ₑ C) (fun w a => (f w a,g w a)) := by
  obtain ⟨g',hg',he⟩ := hg
  obtain ⟨f',hf',hf⟩ := hf
  refine ⟨_,hf'.prod hg',fun w a => ?_⟩
  exact Prod.ext (hf _ _) (he _ _)

lemma Efst (A B : Format) : Eff (A ⊗ₑ B) A (fun _ a => a.1) :=
  ⟨_,(fst A.enc B.enc).comp (snd encD _),fun _ _ => rfl⟩

lemma Esnd (A B : Format) : Eff (A ⊗ₑ B) B (fun _ a => a.2) :=
  ⟨_,(snd A.enc B.enc).comp (snd encD _),fun _ _ => rfl⟩

lemma Eff.fst {f : ∀ w, A.val w → (B ⊗ₑ C).val w}
    (hf : Eff A (B ⊗ₑ C) f) : Eff A B (fun w a => (f w a).1) := (Efst B C).comp hf

lemma Eff.snd {f : ∀ w, A.val w → (B ⊗ₑ C).val w}
    (hf : Eff A (B ⊗ₑ C) f) : Eff A C (fun w a => (f w a).2) := (Esnd B C).comp hf


lemma Eff.congr {f g : ∀ w, A.val w → B.val w}
    (hf : Eff A B f) (e : ∀ w a, f w a = g w a) : Eff A B g := by
  rwa [funext fun w => funext (e w)] at hf

lemma Econst (A : Format) {α : Type} (e : α ↪ Bits) (x : α) :
    Eff A (raw e) (fun _ _ => x) := ⟨_,const x,fun _ _ => rfl⟩

lemma Eff.cond {f g : ∀ w, A.val w → B.val w} {p : ∀ w, A.val w → Bool}
    (hp : Eff A bit p) (hf : Eff A B f) (hg : Eff A B g) :
    Eff A B (fun w a => if p w a then f w a else g w a) := by
  obtain ⟨p',hp',he⟩ := hp
  obtain ⟨g',hg',hg⟩ := hg
  obtain ⟨f',hf',hf⟩ := hf
  refine ⟨_,hp'.ite' hf' hg',fun w a => ?_⟩
  rw [he]
  change (if p w a then _ else _) = _
  split <;> simp_all

lemma Eff.len {f : ∀ w, A.val w → (lst B).val w}
    (hf : Eff A (lst B) f) : Eff A uN (fun w a => (f w a).length) := by
  obtain ⟨f',hf',hf⟩ := hf
  refine ⟨_,(length B.enc (encL := encList B.enc)).comp hf',fun w a => ?_⟩
  simp [Function.comp,hf,uN,raw]


lemma Eff.sized {f : ∀ w, A.val w → B.val w} (hf : Eff A B f) :
    Eff A uN (fun w a => size B w (f w a)) := by
  obtain ⟨f',hf',hf⟩ := hf
  refine ⟨_,(encoding_length B.enc).comp hf',fun w a => ?_⟩
  simp [Function.comp,hf,size,uN,raw]

lemma Eff.map {l : ∀ w, A.val w → List (B.val w)} {f : ∀ w, A.val w → B.val w → C.val w}
    (hl : Eff A (lst B) l) (hf : Eff (A ⊗ₑ B) C (fun w z => f w z.1 z.2)) :
    Eff A (lst C) (fun w a => (l w a).map (f w a)) := by
  obtain ⟨l',hl',el⟩ := hl
  obtain ⟨f',hf',ef⟩ := hf
  let X := encPair encD A.enc
  have hx := ComputableTidilyInPolyTime.fst X B.enc
  have hu := (ComputableTidilyInPolyTime.fst encD A.enc).comp hx
  have hv := (ComputableTidilyInPolyTime.snd encD A.enc).comp hx
  have hy := ComputableTidilyInPolyTime.snd X B.enc
  refine ⟨_,mapWithInput (encA := B.enc) (encB := C.enc) (encIn := X)
    (f := fun q b => f' (q.1,q.2,b)) hl' (hf'.comp (hu.prod (hv.prod hy))),
    fun w a => ?_⟩
  rw [el]
  change ((l w a).map _).map _ = ((l w a).map _).map _
  rw [List.map_map,List.map_map]
  exact List.map_congr_left fun b _ => ef w (a,b)

lemma Eff.fold {l : ∀ w, A.val w → List (B.val w)} {i : ∀ w, A.val w → C.val w}
    {f : ∀ w, A.val w → C.val w → B.val w → C.val w}
    {b : ∀ w, A.val w → ℕ}
    (hl : Eff A (lst B) l) (hi : Eff A C i)
    (hf : Eff ((A ⊗ₑ C) ⊗ₑ B) C (fun w z => f w z.1.1 z.1.2 z.2))
    (hb : Eff A uN b)
    (hs : ∀ w a (xs : List (B.val w)), xs <+: l w a →
       size C w (xs.foldl (f w a) (i w a)) ≤ b w a) :
    Eff A C (fun w a => (l w a).foldl (f w a) (i w a)) := by
  obtain ⟨l',hl',el⟩ := hl
  obtain ⟨i',hi',ei⟩ := hi
  obtain ⟨f',hf',ef⟩ := hf
  obtain ⟨b',hb',eb⟩ := hb
  let X := encPair encD A.enc
  let Y := encPair (encPair X C.enc) B.enc
  let next (x : D × A.rep) (s : C.rep) (y : B.rep) := f' (x.1,(x.2,s),y)
  let step (x : D × A.rep) (s : C.rep) (y : B.rep) :=
    if (C.enc (next x s y)).length ≤ b' x then next x s y else i' x
  have hx := ((ComputableTidilyInPolyTime.fst X C.enc).comp (ComputableTidilyInPolyTime.fst _ B.enc))
  have hn : ComputableTidilyInPolyTime (fun z => next z.1.1 z.1.2 z.2) Y C.enc :=
    hf'.comp (((ComputableTidilyInPolyTime.fst _ _).comp hx).prod
      ((((ComputableTidilyInPolyTime.snd _ _).comp hx).prod ((ComputableTidilyInPolyTime.snd _ _).comp (ComputableTidilyInPolyTime.fst _ _))).prod (ComputableTidilyInPolyTime.snd _ _)))
  have hstep : ComputableTidilyInPolyTime (fun z => step z.1.1 z.1.2 z.2) Y C.enc :=
    ite_decide (condition := fun z => (C.enc (next z.1.1 z.1.2 z.2)).length ≤ b' z.1.1)
      (unary_le.comp (((encoding_length C.enc).comp hn).prod (hb'.comp hx))) hn (hi'.comp hx)
  refine ⟨_,foldlWith (encA := B.enc) (encL := encList B.enc) (step := step) id'
    hl' hi' hstep (hb'.polyBounded.add hi'.polyBounded_length) ?_,?_⟩
  · intro x j _
    generalize List.take j (l' x) = xs
    induction xs using List.reverseRecOn with
    | nil => simp
    | append_singleton xs y _ =>
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
      unfold step
      split <;> omega
  · intro w a
    rw [el,ei]
    change ((l w a).map _).foldl _ _ = _
    suffices hh : ∀ xs : List (B.val w), xs <+: l w a →
        (xs.map (B.code w)).foldl (step (descr w,A.code w a)) (C.code w (i w a)) =
          C.code w (xs.foldl (f w a) (i w a)) from hh _ (List.prefix_refl _)
    intro xs
    induction xs using List.reverseRecOn with
    | nil => intro; rfl
    | append_singleton xs y ih =>
      intro h
      rw [List.map_append,List.foldl_append,ih ((List.prefix_append _ _).trans h)]
      have he : next (descr w,A.code w a) (C.code w (xs.foldl (f w a) (i w a))) (B.code w y) =
          C.code w (f w a (xs.foldl (f w a) (i w a)) y) := ef w ((a,_),y)
      specialize hs w a _ h
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,size] at hs
      simp only [List.map_cons,List.map_nil,List.foldl_append,List.foldl_cons,List.foldl_nil,step,he,eb]
      exact if_pos hs

lemma Eff.app {R S : Type} {r : R ↪ Bits} {s : S ↪ Bits}
    {f : ∀ w, A.val w → R} (hf : Eff A (raw r) f)
    {g : R → S} (hg : ComputableTidilyInPolyTime g r s) :
    Eff A (raw s) (fun w a => g (f w a)) := by
  obtain ⟨f',hf',hf⟩ := hf
  refine ⟨_,hg.comp hf',fun w a => ?_⟩
  exact congrArg g (hf _ _)

lemma Eff.app2 {R S T : Type} {r : R ↪ Bits} {s : S ↪ Bits} {t : T ↪ Bits}
    {f : ∀ w, A.val w → R} {g : ∀ w, A.val w → S} (hf : Eff A (raw r) f)
    (hg : Eff A (raw s) g) {h : R × S → T} (hh : ComputableTidilyInPolyTime h (encPair r s) t) :
    Eff A (raw t) (fun w a => h (f w a,g w a)) := by
  obtain ⟨f',hf',hf⟩ := hf
  obtain ⟨g',hg',hg⟩ := hg
  refine ⟨_,hh.comp (hf'.prod hg'),fun w a => ?_⟩
  exact congrArg h (Prod.ext (hf _ _) (hg _ _))

lemma Eff.range {f : ∀ w, A.val w → ℕ} (hf : Eff A uN f) :
    Eff A (lst uN) (fun w a => List.range (f w a)) := by
  obtain ⟨f',hf',hf⟩ := hf
  refine ⟨_,ComputableTidilyInPolyTime.range.comp hf',fun w a => ?_⟩
  simp [Function.comp,hf,uN,raw]

lemma Eff.rev {f : ∀ w, A.val w → List (B.val w)} (hf : Eff A (lst B) f) :
    Eff A (lst B) (fun w a => (f w a).reverse) := by
  obtain ⟨f',hf',hf⟩ := hf
  refine ⟨_,(listReverse B.enc).comp hf',fun w a => ?_⟩
  simp [Function.comp,hf,lst]

lemma Eff.bits {f : ∀ w, A.val w → ℕ} (hf : Eff A bN f) :
    Eff A (lst bit) (fun w a => (f w a).bits) := by
  obtain ⟨f',hf',hf⟩ := hf
  refine ⟨_,bitsToList.comp (ComputableTidilyInPolyTime.natBits.comp hf'),fun w a => ?_⟩
  simp [Function.comp,hf,bit,raw,lst]

lemma Eff.get [Inhabited B.rep] {l : ∀ w, A.val w → List (B.val w)}
    {i : ∀ w, A.val w → ℕ} {d : ∀ w, A.val w → B.val w}
    (hl : Eff A (lst B) l) (hi : Eff A uN i) (hd : Eff A B d) :
    Eff A B (fun w a => (l w a).getD (i w a) (d w a)) := by
  have hp := hi.app2 hl.len unary_lt
  obtain ⟨p',hp',ep⟩ := hp
  obtain ⟨l',hl',el⟩ := hl
  obtain ⟨i',hi',ei⟩ := hi
  obtain ⟨d',hd',ed⟩ := hd
  have hv := (listGetD (encA := B.enc) (encL := encList B.enc) default).comp (hl'.prod hi')
  refine ⟨_,hp'.ite' hv hd',fun w a => ?_⟩
  simp only [Function.comp_apply,ep,el,ei,ed,lst,id_eq,decide_eq_true_eq]
  by_cases h : i w a < (l w a).length
  · simp [List.getD_eq_getElem?_getD,h]
  · simp [List.getD_eq_getElem?_getD,h]

lemma Eff.iter {n : ∀ w, A.val w → ℕ} {i : ∀ w, A.val w → C.val w}
    {f : ∀ w, A.val w → C.val w → C.val w}
    {b : ∀ w, A.val w → ℕ}
    (hn : Eff A uN n) (hi : Eff A C i)
    (hf : Eff (A ⊗ₑ C) C (fun w z => f w z.1 z.2))
    (hb : Eff A uN b)
    (hs : ∀ w a j, j ≤ n w a → size C w ((f w a)^[j] (i w a)) ≤ b w a) :
    Eff A C (fun w a => (f w a)^[n w a] (i w a)) := by
  have he (w : W) (a : A.val w) (xs : List ℕ) :
      xs.foldl (fun s _ => f w a s) (i w a) = (f w a)^[xs.length] (i w a) := by
    induction xs using List.reverseRecOn with
    | nil => rfl
    | append_singleton xs y ih => simp [List.foldl_append,ih,Function.iterate_succ_apply']
  refine (hn.range.fold (f := fun w a s _ => f w a s) hi (hf.comp (Efst _ _)) hb ?_).congr ?_
  · intro w a xs h
    rw [he]
    exact hs _ _ _ (by simpa using h.length_le)
  · intro w a; rw [he,List.length_range]

lemma Ecard (A : Format) : Eff A bN (fun w _ => Fintype.card w.F) := by
  have hd := fst encD A.enc
  refine ⟨_,binary_pow.comp (hd.fst'.prod hd.snd'.fst'),fun w a => ?_⟩
  exact w.P.cardinality.symm

def width (w : W) := w.P.k*w.P.digitWidth
lemma Ewidth (A : Format) : Eff A uN (fun w _ => width w) := by
  have hd := fst encD A.enc
  exact ⟨_,unary_mul.comp (hd.snd'.fst'.prod hd.snd'.snd'.fst'),fun _ _ => rfl⟩

lemma size_elt (w : W) (a : w.F) : size elt w a = width w := by
  simp [size,elt,encBits,Presentation.encodeElement,List.length_flatMap,
    width,Function.comp_def,fixedBits]

lemma Eff.powAny {f : ∀ w, A.val w → B.val w} {n : ∀ w, A.val w → ℕ}
    {init : ∀ w, A.val w → B.val w} {step : ∀ w, A.val w → B.val w → Bool → B.val w}
    {res : ∀ w, A.val w → ℕ → B.val w} {b : ∀ w, A.val w → ℕ}
    (hn : Eff A bN n) (hi : Eff A B init)
    (hst : Eff ((A ⊗ₑ B) ⊗ₑ bit) B (fun w z => step w z.1.1 z.1.2 z.2))
    (hb : Eff A uN b)
    (hinit : ∀ w a, init w a = res w a 0)
    (hstep : ∀ w a i c, step w a (res w a i) c = res w a (Nat.bit c i))
    (hs : ∀ w a j, size B w (res w a j) ≤ b w a)
    (hf : ∀ w a, res w a (n w a) = f w a) : Eff A B f := by
  have he (w : W) (a : A.val w) (xs : List Bool) :
      xs.foldl (step w a) (init w a) = res w a (ofBits xs.reverse) := by
    induction xs using List.reverseRecOn with
    | nil => exact hinit _ _
    | append_singleton xs y ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,ih,hstep,List.reverse_append]
      rfl
  refine (hn.bits.rev.fold (f := step) hi hst hb ?_).congr ?_
  · intro w a xs _
    rw [he]; exact hs _ _ _
  · intro w a; rw [he,List.reverse_reverse,ofBits,Nat.foldr_bit_bits,hf]

end
open Turing.MultiTapeTM Polynomial ComputableTidilyInPolyTime
set_option maxHeartbeats 1000000

variable {A B : Format}

local instance : Arithmetic := uniform_arithmetic
lemma Ezero (A : Format) : Eff A elt (fun _ _ => 0) := Arithmetic.zero.comp (Econst _ encBool false)
lemma Eone (A : Format) : Eff A elt (fun _ _ => 1) := Arithmetic.one.comp (Econst _ encBool false)
abbrev Emul := Arithmetic.mul
abbrev Esub := Arithmetic.sub
abbrev Eeq := Arithmetic.eq
abbrev Einv := Arithmetic.inv
abbrev Emono := Arithmetic.mono
abbrev EsubP := Arithmetic.subP
abbrev EmulP := Arithmetic.mulP
abbrev EdivP := Arithmetic.divP
abbrev EmodP := Arithmetic.modP

lemma Eff.list {p : ∀ w, A.val w → Polynomial w.F} (hp : Eff A poly p) :
    Eff A (lst elt) (fun w a => (p w a).coeffList) := hp

lemma Eff.degree {p : ∀ w, A.val w → Polynomial w.F} (hp : Eff A poly p) :
    Eff A uN (fun w a => deg (p w a)) :=
  hp.list.len.congr (fun _ _ => length_coeffList_eq_withBotSucc_degree _)

lemma d_eq {F : Type} [Field F] {p : Polynomial F} (hp : p ≠ 0) : deg p = p.natDegree + 1 := by
  rw [deg,withBotSucc_degree_eq_natDegree_add_one hp]

@[simp] lemma d_zero {F : Type} [Field F] : deg (0 : Polynomial F) = 0 := by simp [deg]

lemma d_le {F : Type} [Field F] (p : Polynomial F) (n : ℕ) :
    deg p ≤ n ↔ p.degree < (n : WithBot ℕ) := by
  by_cases hp : p = 0
  · simp [hp]
  rw [d_eq hp,degree_eq_natDegree hp]
  norm_cast

lemma d_nd {F : Type} [Field F] (p : Polynomial F) : p.natDegree ≤ deg p := by
  by_cases hp : p = 0
  · simp [hp]
  rw [d_eq hp];omega

lemma Eff.coeff {p : ∀ w, A.val w → Polynomial w.F}
    {i : ∀ w, A.val w → ℕ} (hp : Eff A poly p) (hi : Eff A uN i) :
    Eff A elt (fun w a => (p w a).coeff (i w a)) := by
  refine (hp.list.rev.get hi (Ezero A)).congr ?_
  intro w a
  rw [coeffList,← List.map_reverse,List.reverse_reverse,List.getD_eq_getElem?_getD]
  by_cases h : i w a < deg (p w a)
  · rw [List.getElem?_eq_getElem (by simpa [deg] using h)]
    simp
  · rw [List.getElem?_eq_none (by simpa [deg] using le_of_not_gt h)]
    exact (coeff_eq_zero_of_degree_lt ((d_le _ _).mp (le_of_not_gt h))).symm

lemma Eadd : Eff (elt ⊗ₑ elt) elt (fun _ z => z.1 + z.2) := by
  refine (Esub.comp ((Efst elt elt).pair (Esub.comp ((Ezero _).pair (Esnd elt elt))))).congr ?_
  intros; simp

lemma Esum {n : ∀ w, A.val w → ℕ} {f : ∀ w, A.val w → ℕ → w.F}
    (hn : Eff A uN n) (hf : Eff (A ⊗ₑ uN) elt (fun w z => f w z.1 z.2)) :
    Eff A elt (fun w a => ∑ i ∈ Finset.range (n w a), f w a i) := by
  have hz := Efst (A ⊗ₑ elt) uN
  have hs := Eadd.comp (hz.snd.pair (hf.comp (hz.fst.pair (Esnd _ _))))
  refine (hn.range.fold (f := fun w a s i => s + f w a i) (Ezero _) hs (Ewidth _)
    (fun w _ _ _ => (size_elt w _).le)).congr ?_
  intro w a
  generalize n w a = m
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ,List.foldl_append,ih,Finset.sum_range_succ]

noncomputable section

variable {K : Type} [Field K]

lemma deg_lt {p q : K[X]} : deg p < deg q ↔ degree p < degree q := by
  by_cases h : q = 0
  · simp [h]
  rw [d_eq h,Nat.lt_succ_iff,d_le,degree_eq_natDegree h]

lemma deg_le {p q : K[X]} : deg p ≤ deg q ↔ degree p ≤ degree q := by
  rw [← not_lt,← not_lt (a := q.degree),deg_lt]

lemma deg_eq_zero {p : K[X]} : deg p = 0 ↔ p = 0 := by
  by_cases h : p = 0
  · simp [h]
  simp [d_eq h,h]

lemma nd_eq (p : K[X]) : p.natDegree = deg p - 1 := by
  by_cases hp : p = 0
  · simp [hp]
  rw [d_eq hp];omega

lemma Eff.natDeg {p : ∀ w, A.val w → Polynomial w.F} (hp : Eff A poly p) :
    Eff A uN (fun w z => (p w z).natDegree) :=
  (hp.degree.app2 (Econst _ encUnary 1) unary_sub).congr (fun _ _ => (nd_eq _).symm)

lemma Eff.lead {p : ∀ w, A.val w → Polynomial w.F} (hp : Eff A poly p) :
    Eff A elt (fun w z => (p w z).leadingCoeff) := hp.coeff hp.natDeg

lemma EzP (A : Format) : Eff A poly (fun _ _ => 0) := by
  refine (Emono.comp ((Econst A encUnary 0).pair (Ezero _))).congr ?_
  intros;simp

lemma Eplus : Eff (poly ⊗ₑ poly) poly (fun _ z => z.1 + z.2) := by
  refine (EsubP.comp ((Efst poly poly).pair (EsubP.comp ((EzP _).pair (Esnd poly poly))))).congr ?_
  intros;simp

lemma size_pair (A B : Format) (w : W) (x : A.val w) (y : B.val w) :
    size (A ⊗ₑ B) w (x,y) = 2*size A w x+1+size B w y := by
  exact length_encPair (enc₁ := A.enc) (enc₂ := B.enc) (A.code w x,B.code w y)

lemma size_poly (w : W) (p : w.F[X]) : size poly w p ≤ deg p * (2*width w+1) := by
  rw [← show p.coeffList.length = deg p from length_coeffList_eq_withBotSucc_degree p,
    ← List.length_map (f := w.P.encodeElement)]
  refine length_encList_le encBits _ ?_
  intro x hx
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  exact (size_elt w a).le


lemma EconstP : Eff elt poly (fun _ x => C x) := by
  refine (Emono.comp ((Econst elt encUnary 0).pair (EId _))).congr ?_
  intros; simp

lemma EXp : Eff uN poly (fun _ n => X^n) := by
  refine (Emono.comp ((EId uN).pair (Eone _))).congr ?_
  intros; simp

lemma EpolyBound {n : ∀ w, A.val w → ℕ} (hn : Eff A uN n) :
    Eff A uN (fun w a => n w a * (2*width w+1)) :=
  hn.app2 (((Econst _ encUnary 2).app2 (Ewidth _) unary_mul).app2 (Econst _ encUnary 1)
    unary_add) unary_mul

open FuzzyExtractors.ImprovedJS

abbrev Row (K : Type) [Field K] := Polynomial K × Polynomial K
abbrev Rows (K : Type) [Field K] := Row K × Row K
abbrev rowFmt := poly ⊗ₑ poly
abbrev rowsFmt := rowFmt ⊗ₑ rowFmt

def euStep (k : ℕ) (z : Rows K) : Rows K :=
  if deg z.2.1 ≤ k then z else
    (z.2, z.1.1 % z.2.1, z.1.2 - z.1.1 / z.2.1 * z.2.2)

def euRows (k : ℕ) (p g : K[X]) (i : ℕ) :=
  (euStep k)^[i] ((p,0),(g % p,1))

def guess (k : ℕ) (p g : K[X]) :=
  let z := euRows k p g (deg p)
  z.2.1 / z.2.2

lemma d_mul {a b : K[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    deg (a*b)+1 = deg a + deg b := by
  rw [d_eq (mul_ne_zero ha hb),d_eq ha,d_eq hb,natDegree_mul ha hb]
  omega

lemma d_div {a b : K[X]} (hb : b ≠ 0) (h : deg b ≤ deg a) :
    a / b ≠ 0 ∧ deg b + deg (a/b) = deg a + 1 := by
  have hq : a / b ≠ 0 := mt (Polynomial.div_eq_zero_iff hb).mp (not_lt.mpr (deg_le.mp h))
  refine ⟨hq,?_⟩
  rw [← d_mul hb hq]
  unfold deg
  rw [degree_mul,degree_add_div hb (deg_le.mp h)]

def Invar (s k i : ℕ) (z : Rows K) : Prop :=
  deg z.2.1 < deg z.1.1 ∧ deg z.1.2 < deg z.2.2 ∧
  deg z.1.1 + deg z.2.2 = s + 1 ∧
  min k (s-1) < deg z.1.1 ∧
  (deg z.2.1 ≤ k ∨ deg z.2.1 + i ≤ s)

lemma euInv {p : K[X]} (hp : p ≠ 0) (g : K[X]) (k i : ℕ) :
    Invar (deg p) k i (euRows k p g i) := by
  induction i with
  | zero =>
    have hh : deg (g%p) < deg p := deg_lt.mpr (degree_mod_lt g hp)
    have h1 : deg (1 : K[X]) = 1 := by rw [d_eq one_ne_zero];simp
    simp only [Invar,euRows,Function.iterate_zero_apply,d_zero,h1]
    exact ⟨hh,by decide,trivial,by omega,.inr (by omega)⟩
  | succ i ih =>
    let z := euRows k p g i
    have he : euRows k p g (i+1) = euStep k z := Function.iterate_succ_apply' _ _ _
    obtain ⟨ha,hb,hc,hd,hi⟩ : Invar (deg p) k i z := ih
    rw [he,euStep]
    split
    next h => exact ⟨ha,hb,hc,hd,.inl h⟩
    next h =>
      have hn : z.2.1 ≠ 0 := mt deg_eq_zero.mpr (by omega)
      have hu : z.2.2 ≠ 0 := mt deg_eq_zero.mpr (by omega)
      have hm := deg_lt.mpr (degree_mod_lt z.1.1 hn)
      obtain ⟨hq,hdq⟩ := d_div hn ha.le
      have hs := d_mul hq hu
      have hh : deg (z.1.1 / z.2.1 * z.2.2) > deg z.2.2 := by omega
      have heq : deg (z.1.2 - z.1.1 / z.2.1 * z.2.2) = deg (z.1.1 / z.2.1 * z.2.2) := by
        unfold deg
        rw [degree_sub_eq_right_of_degree_lt (deg_lt.mp (hb.trans hh))]
      simp only [Invar,heq]
      omega

lemma euEval (p g : K[X]) (k i : ℕ) (x : K) (hx : p.eval x = 0) :
    let z := euRows k p g i
    z.1.1.eval x = z.1.2.eval x * g.eval x ∧ z.2.1.eval x = z.2.2.eval x * g.eval x := by
  induction i with
  | zero => simp [euRows,hx,EuclideanDomain.mod_eq_sub_mul_div]
  | succ i ih =>
    let z := euRows k p g i
    have he : euRows k p g (i+1) = euStep k z := Function.iterate_succ_apply' _ _ _
    obtain ⟨ha,hb⟩ : z.1.1.eval x = z.1.2.eval x * g.eval x ∧
        z.2.1.eval x = z.2.2.eval x * g.eval x := ih
    rw [he,euStep]
    split
    · exact ⟨ha,hb⟩
    · refine ⟨hb,?_⟩
      simp only [EuclideanDomain.mod_eq_sub_mul_div,eval_sub,eval_mul,ha,hb]
      ring

lemma guess_eq [DecidableEq K] {s t : ℕ} (ht : t ≤ s)
    {p g low : K[X]} {r : Finset K} (hd : deg p = s+1) (he : ∀ x ∈ r, p.eval x = 0)
    (hl : low.degree < ((s - t : ℕ) : WithBot ℕ))
    (ha : 2*s - t ≤ 2*(r.filter fun x => low.eval x = g.eval x).card) :
    guess (s-t/2) p g = low := by
  let k := s - t/2
  let z := euRows k p g (deg p)
  have hp : p ≠ 0 := mt deg_eq_zero.mpr (by omega)
  obtain ⟨_,hb,hc,hd',hi⟩ : Invar (deg p) k (deg p) z := euInv hp _ _ _
  have hn : z.2.2 ≠ 0 := mt deg_eq_zero.mpr (by omega)
  have hz : deg z.2.1 ≤ k := by omega
  have hb' : deg z.2.2 ≤ t/2 + 1 := by unfold k at *;omega
  have hh : deg (z.2.2 * low) ≤ k := by
    by_cases h : low = 0
    · simp [h]
    have hw := d_mul hn h
    have := (d_le _ _).mpr hl
    unfold k
    omega
  have hu : z.2.1 - z.2.2 * low = 0 := by
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero (r.filter fun x => low.eval x = g.eval x)
    · apply (degree_sub_le _ _).trans_lt
      exact max_lt ((d_le _ _).mp (by unfold k at *;omega)) ((d_le _ _).mp (by unfold k at *;omega))
    · intro x hx
      obtain ⟨hr,heq⟩ := Finset.mem_filter.mp hx
      rw [eval_sub,eval_mul,heq]
      exact sub_eq_zero.mpr (euEval p g k (deg p) x (he x hr)).2
  change z.2.1 / z.2.2 = _
  rw [sub_eq_zero.mp hu]
  exact mul_div_cancel_left₀ low hn

lemma Eeu : Eff (uN ⊗ₑ rowsFmt) rowsFmt (fun _ a => euStep a.1 a.2) := by
  have hz := Esnd uN rowsFmt
  have hk := Efst uN rowsFmt
  have ht := hz.snd.fst.degree.app2 hk unary_le
  have hd := EdivP.comp (hz.fst.fst.pair hz.snd.fst)
  have hm := EmodP.comp (hz.fst.fst.pair hz.snd.fst)
  have hs := EsubP.comp (hz.fst.snd.pair (EmulP.comp (hd.pair hz.snd.snd)))
  refine (ht.cond hz (hz.snd.pair (hm.pair hs))).congr ?_
  intros; simp only [euStep,decide_eq_true_eq]

def both (k : ℕ) := 2*k+1+k

lemma Eboth {f : ∀ w, A.val w → ℕ} (hf : Eff A uN f) :
    Eff A uN (fun w a => both (f w a)) :=
  (((Econst _ encUnary 2).app2 hf unary_mul).app2 (Econst _ encUnary 1) unary_add).app2 hf unary_add

lemma szBoth {w : W} {x : A.val w} {y : B.val w} {k : ℕ}
    (hx : size A w x ≤ k) (hy : size B w y ≤ k) :
    size (A ⊗ₑ B) w (x,y) ≤ both k := by rw [size_pair,both];omega

abbrev argFmt := uN ⊗ₑ poly ⊗ₑ poly
lemma Eguess : Eff argFmt poly (fun _ a => guess a.1 a.2.1 a.2.2) := by
  have hp := (Esnd uN (poly ⊗ₑ poly)).fst
  have hg := (Esnd uN (poly ⊗ₑ poly)).snd
  have hl := (hp.degree.app2 hg.degree unary_add).app2 (Econst _ encUnary 1) unary_add
  have h0 := (hp.pair (EzP _)).pair
    ((EmodP.comp (hg.pair hp)).pair (EconstP.comp (Eone _)))
  have hst := Eeu.comp ((Efst argFmt rowsFmt).fst.pair (Esnd _ _))
  have hr : Eff argFmt rowsFmt (fun _ a => euRows a.1 a.2.1 a.2.2 (deg a.2.1)) := by
    refine hp.degree.iter (A := argFmt) (C := rowsFmt) (f := fun _ a => euStep a.1)
      h0 hst (Eboth (Eboth (EpolyBound hl))) ?_
    intro w a j hj
    rcases a with ⟨k,p,g⟩
    let z := euRows k p g j
    let u := deg p + deg g + 1
    have hs : deg z.1.1 ≤ u ∧ deg z.1.2 ≤ u ∧ deg z.2.1 ≤ u ∧ deg z.2.2 ≤ u := by
      unfold u
      by_cases h : p = 0
      · change j ≤ deg p at hj
        have hj0 : j = 0 := by simpa [h] using hj
        simp [z,h,hj0,euRows,d_eq (one_ne_zero : (1 : w.F[X]) ≠ 0)]
      · obtain ⟨ha,hb,hc,_,_⟩ : Invar (deg p) k j z := euInv h g k j
        omega
    have hu (q : w.F[X]) (hq : deg q ≤ u) :
        size poly w q ≤ u * (2*width w+1) :=
      (size_poly _ _).trans (Nat.mul_le_mul_right _ hq)
    exact szBoth (szBoth (hu _ hs.1) (hu _ hs.2.1))
      (szBoth (hu _ hs.2.2.1) (hu _ hs.2.2.2))
  exact EdivP.comp hr.snd


def points (xs : List K) : K[X] := xs.foldl (fun p x => p * (X - C x)) 1

lemma points_prop (xs : List K) : deg (points xs) = xs.length + 1 ∧
    points xs = (xs.map fun x => X - C x).prod := by
  induction xs using List.reverseRecOn with
  | nil => simp [points,d_eq (one_ne_zero : (1 : K[X]) ≠ 0)]
  | append_singleton xs y ih =>
    have hn : points xs ≠ 0 := mt deg_eq_zero.mpr (by omega)
    have he := d_mul hn (X_sub_C_ne_zero y)
    rw [d_eq (X_sub_C_ne_zero y),natDegree_X_sub_C] at he
    rw [show points (xs++[y]) = points xs * (X-C y) by simp [points,List.foldl_append]]
    constructor
    · simp only [List.length_append,List.length_cons,List.length_nil];omega
    · simp [ih.2]

lemma points_zero (xs : List K) (x : K) (h : x ∈ xs) : (points xs).eval x = 0 := by
  rw [(points_prop xs).2,eval_list_prod]
  apply List.prod_eq_zero
  exact List.mem_map.mpr ⟨X - C x, List.mem_map.mpr ⟨x,h,rfl⟩,by simp⟩

set_option maxHeartbeats 220000
lemma Epoints : Eff (lst elt) poly (fun _ l => points l) := by
  let a := lst elt
  have hf := Efst (a ⊗ₑ poly) elt
  have hx := EsubP.comp ((EXp.comp (Econst _ encUnary 1)).pair (EconstP.comp (Esnd (a ⊗ₑ poly) elt)))
  have hi : Eff (lst elt) poly (fun _ _ => 1) := by
    refine (EconstP.comp (Eone _)).congr ?_
    intros; simp
  have hs : Eff ((a ⊗ₑ poly) ⊗ₑ elt) poly (fun _ z => z.1.2 * (X - C z.2)) := by
    refine (EmulP.comp (hf.snd.pair hx)).congr ?_
    intros; simp
  refine (EId (lst elt)).fold (A := lst elt) (B := elt) (C := poly) (f := fun _ _ p x => p * (X - C x)) hi hs
    (EpolyBound ((EId (lst elt)).len.app2 (Econst _ encUnary 1) unary_add)) ?_
  intro w l xs h
  refine (size_poly w (points xs)).trans (Nat.mul_le_mul_right _ ?_)
  rw [(points_prop xs).1]
  exact Nat.succ_le_succ h.length_le

def topStep (s : ℕ) (as : List K) (p : K[X]) (i : ℕ) :=
  p + C (as.getD i 0) * X ^ (s-1-i)

def topPart (s : ℕ) (as : List K) :=
  (List.range as.length).foldl (topStep s as) (X^s)

lemma topBound (s : ℕ) (as : List K) (l : List ℕ) :
    deg (l.foldl (topStep s as) (X^s)) ≤ s+1 := by
  induction l using List.reverseRecOn with
  | nil => simp [d_eq (pow_ne_zero s (X_ne_zero : (X : K[X]) ≠ 0))]
  | append_singleton l i ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,topStep]
    apply (d_le _ _).mpr
    apply (degree_add_le _ _).trans_lt
    exact max_lt ((d_le _ _).mp ih) ((degree_C_mul_X_pow_le _ _).trans_lt (by norm_cast;omega))

lemma topEq (s t : ℕ) (a : Fin t → K) : topPart s (List.ofFn a) = pHigh s t a := by
  have he (m : ℕ) : (List.range m).foldl (topStep s (List.ofFn a)) (X^s) =
      X^s + ∑ i ∈ Finset.range m, C ((List.ofFn a).getD i 0) * X ^ (s-1-i) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,topStep,
        Finset.sum_range_succ,add_assoc]
  rw [topPart,List.length_ofFn,he,pHigh,← Fin.sum_univ_eq_sum_range]
  simp [List.getD_eq_getElem?_getD]

abbrev topFmt := uN ⊗ₑ lst elt
lemma Etop : Eff topFmt poly (fun _ a => topPart a.1 a.2) := by
  have hf := Efst (topFmt ⊗ₑ poly) uN
  have hi := Esnd (topFmt ⊗ₑ poly) uN
  have hdeg := (hf.fst.fst.app2 (Econst _ encUnary 1) unary_sub).app2 hi unary_sub
  have hc := hf.fst.snd.get hi (Ezero _)
  have hs := Eplus.comp (hf.snd.pair (Emono.comp (hdeg.pair hc)))
  have hn := Efst uN (lst elt)
  refine (Esnd uN (lst elt)).len.range.fold
    (A := topFmt) (C := poly) (f := fun _ a => topStep a.1 a.2)
    (EXp.comp hn) hs (EpolyBound (hn.app2 (Econst _ encUnary 1) unary_add)) ?_
  intro w a xs _
  exact (size_poly _ _).trans (Nat.mul_le_mul_right _ (topBound a.1 a.2 xs))

lemma Eeval : Eff (poly ⊗ₑ elt) elt (fun _ a => a.1.eval a.2) := by
  have hr := EsubP.comp ((EXp.comp (Econst (poly ⊗ₑ elt) encUnary 1)).pair
    (EconstP.comp (Esnd _ _)))
  refine ((EmodP.comp ((Efst _ _).pair hr)).coeff (Econst _ encUnary 0)).congr ?_
  intros; simp [mod_X_sub_C_eq_C_eval]

lemma Eff.filter {l : ∀ w, A.val w → List (B.val w)} {f : ∀ w, A.val w → B.val w → Bool}
    (hl : Eff A (lst B) l) (hf : Eff (A ⊗ₑ B) bit (fun w z => f w z.1 z.2)) :
    Eff A (lst B) (fun w a => (l w a).filter (f w a)) := by
  obtain ⟨l',hl',el⟩ := hl
  obtain ⟨f',hf',ef⟩ := hf
  let X := encPair encD A.enc
  have hx := ComputableTidilyInPolyTime.fst X B.enc
  have hu := (ComputableTidilyInPolyTime.fst encD A.enc).comp hx
  have hv := (ComputableTidilyInPolyTime.snd encD A.enc).comp hx
  have hy := ComputableTidilyInPolyTime.snd X B.enc
  refine ⟨_,filterWithInput (encA := B.enc) (encIn := X)
    (test := fun q b => f' (q.1,q.2,b)) hl' (hf'.comp (hu.prod (hv.prod hy))),
    fun w a => ?_⟩
  rw [el]
  change ((l w a).map _).filter _ = ((l w a).filter _).map _
  generalize l w a = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hh : f' (descr w,A.code w a,B.code w x) = f w a x := ef w (a,x)
    simp only [List.map_cons,List.filter_cons,hh]
    split <;> simp [ih]

def hits [DecidableEq K] (p q : K[X]) (xs : List K) :=
  (xs.filter fun x => decide (p.eval x = q.eval x)).length

lemma hits_eq [DecidableEq K] (p q : K[X]) (xs : List K) (h : xs.Nodup) :
    hits p q xs = (xs.toFinset.filter fun x => p.eval x = q.eval x).card := by
  rw [hits,← List.toFinset_card_of_nodup (h.filter _),List.toFinset_filter]
  simp

def target [DecidableEq K] (xs as : List K) :=
  let s := xs.length
  let t := as.length
  let g := topPart s as
  let q := guess (s-t/2) (points xs) g
  if deg q ≤ s-t then
    if 2*s-t ≤ 2*hits q g xs then g-q else 0
  else 0

abbrev decFmt := lst elt ⊗ₑ lst elt

lemma Etarget : Eff decFmt poly (fun _ a => target a.1 a.2) := by
  have hx := Efst (lst elt) (lst elt)
  have hy := Esnd (lst elt) (lst elt)
  have hs := hx.len
  have ht := hy.len
  have h2 := Econst decFmt encUnary 2
  have hg := Etop.comp (hs.pair hy)
  have hk := hs.app2 (ht.app2 h2 unary_div) unary_sub
  have hq := Eguess.comp (hk.pair ((Epoints.comp hx).pair hg))
  have hf := Efst decFmt elt
  have he := Eeq.comp ((Eeval.comp ((hq.comp hf).pair (Esnd _ _))).pair
    (Eeval.comp ((hg.comp hf).pair (Esnd _ _))))
  have hl := hx.filter (A := decFmt) (B := elt) (f := fun _ a x =>
    decide ((guess (a.1.length-a.2.length/2) (points a.1) (topPart a.1.length a.2)).eval x =
      (topPart a.1.length a.2).eval x)) he
  have hle := hq.degree.app2 (hs.app2 ht unary_sub) unary_le
  have ha := ((h2.app2 hs unary_mul).app2 ht unary_sub).app2 (h2.app2 hl.len unary_mul) unary_le
  refine (hle.cond (ha.cond (EsubP.comp (hg.pair hq)) (EzP _)) (EzP _)).congr ?_
  intros; simp only [target,hits,decide_eq_true_eq]; rfl

lemma target_spec [DecidableEq K] {s t : ℕ} (ht : t ≤ s)
    (xs : List K) (hs : xs.length = s) (hn : xs.Nodup) (a : Fin t → K) :
    let f := target xs (List.ofFn a)
    f.natDegree ≤ s ∧
    (((¬ ∃ low, Step3Cond s t a xs.toFinset low) ∧ f = 0) ∨
     ∃ low, Step3Cond s t a xs.toFinset low ∧ f = pHigh s t a - low) := by
  classical
  let g := pHigh s t a
  let q := guess (s-t/2) (points xs) g
  have hq (low : K[X]) (hl : Step3Cond s t a xs.toFinset low) : q = low := by
    refine guess_eq ht (r := xs.toFinset) ((points_prop xs).1.trans (by rw [hs]))
      (fun x hx => points_zero xs x (List.mem_toFinset.mp hx)) hl.1 hl.2
  have hf : target xs (List.ofFn a) = if Step3Cond s t a xs.toFinset q then g-q else 0 := by
    unfold target
    simp only [hs,List.length_ofFn,topEq,Step3Cond,d_le,hits_eq _ _ xs hn,g,q]
    split <;> simp_all
  rw [hf]
  by_cases h : Step3Cond s t a xs.toFinset q
  · rw [if_pos h]
    refine ⟨?_,.inr ⟨q,h,rfl⟩⟩
    have hg : deg g ≤ s+1 := by
      rw [show g = topPart s (List.ofFn a) from (topEq _ _ _).symm]
      exact topBound _ _ _
    have hd : deg (g-q) ≤ s+1 := by
      apply (d_le _ _).mpr
      apply (degree_sub_le _ _).trans_lt
      exact max_lt ((d_le _ _).mp hg) ((d_le _ _).mp (((d_le _ _).mpr h.1).trans (by omega)))
    rw [nd_eq];omega
  · rw [if_neg h]
    refine ⟨by simp,.inl ⟨?_,rfl⟩⟩
    rintro ⟨low,hl⟩
    exact h ((hq low hl).symm ▸ hl)

end
end FuzzyExtractors.ImprovedJSFull.Uniform
open FuzzyExtractors.ImprovedJSFull.Uniform FuzzyExtractors.ImprovedJS

theorem solution :
    ∃ f : ∀ w : W, List w.F × List w.F → Polynomial w.F,
      Eff (lst elt ⊗ₑ lst elt) poly f ∧
      ∀ (w : W) (s t : ℕ), t ≤ s → ∀ (xs : List w.F), xs.length = s → xs.Nodup →
      ∀ (a : Fin t → w.F), let h := f w (xs,List.ofFn a)
      h.natDegree ≤ s ∧
      (((¬ ∃ low, Step3Cond s t a xs.toFinset low) ∧ h = 0) ∨
       ∃ low, Step3Cond s t a xs.toFinset low ∧ h = pHigh s t a - low) := by
  exact ⟨fun _ z => target z.1 z.2,Etarget,fun _ _ _ ht xs hs hn a => target_spec ht xs hs hn a⟩
