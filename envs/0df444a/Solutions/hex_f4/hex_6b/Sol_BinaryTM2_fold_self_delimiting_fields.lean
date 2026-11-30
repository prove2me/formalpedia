-- Prove2me | solution 1 for BinaryTM2.fold_self_delimiting_fields
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T15:01:53.002694+00:00
-- url     : https://prove2.me/submissions/fe4079df-2d64-4fe8-acf5-bb9a159d8a06

import Mathlib
import Definitions.hex_e2.hex_14.Def_OAILP_QF_BitStackFold
import Definitions.hex_ed.hex_95.Def_OAILP_QF_BitStackWords

open Function OAI.ExactQuantumFactoring.BitStackProgram

namespace PackingStreams
noncomputable section
private abbrev W := List Bool
private def trimFront : (n : ℕ) → Procedure (id : W→W) id (fun w=>w.drop n)
  | 0 => (Procedure.identity (id : W→W)).congrFun (by simp)
  | n+1 => ((trimFront n).comp Procedure.tail).congrFun (by
      intro w; cases w <;> simp [Function.comp_def])
private def trimEnd (n : ℕ) : Procedure (id : W→W) id (fun w=>(w.reverse.drop n).reverse) :=
  (Procedure.reverse.comp ((trimFront n).comp Procedure.reverse)).congrFun (fun _=>rfl)

private def change {A B C D : Type} {ea : A→W} {eb : B→W} {ec : C→W} {ed : D→W}
    {f : A→B} (p : Procedure ea eb f) (g : C→A) (h : C→D)
    (hi : ∀ x, ea (g x)=ec x) (ho : ∀ x, eb (f (g x))=ed (h x)) : Procedure ec ed h :=
  (((p.precompose g).congrEncoding hi (fun _=>rfl)).result ho)

private def split {A : Type} (ea : A→W) (a₀ : A)
    (read : Procedure (fun p : A×W=>ea p.1++p.2) (prodCode ea (id : W→W)) id) :
    Procedure (fun xs : List A=>xs.flatMap ea) (prodCode ea (fun xs : List A=>xs.flatMap ea))
      (fun xs=>(xs.headD a₀,xs.tail)) := by
  let raw := fun xs : List A=>xs.flatMap ea
  let add := Procedure.append.comp ((Procedure.identity (id : W→W)).pair
    (Procedure.constant (id : W→W) (id : W→W) (ea a₀)))
  let add' : Procedure raw (fun p : A×W=>ea p.1++p.2)
      (fun l : List A => (l.headD a₀, ((l++[a₀]).tail).flatMap ea)) :=
    change add raw _ (fun _=>rfl) (by
      intro l; cases l <;> simp [raw,Function.comp_def,List.append_assoc])
  let rest := (Procedure.identity ea).parallel (trimEnd (ea a₀).length)
  let p := rest.comp (read.comp add')
  apply p.result
  intro l
  cases l with
  | nil => simp [p,rest,add',Function.comp_def,prodCode,pairBits]
  | cons a l =>
    simp [p,rest,add',Function.comp_def,prodCode,pairBits,List.reverse_append,
      List.drop_append, List.reverse_reverse]

private def next {A S : Type} (g : S→A→S) : List A × S → List A × S
  | ([],s)=>([],s)
  | (x::xs,s)=>(xs,g s x)

private def nextP {A S : Type} (ea : A→W) (es : S→W) (a₀ : A) (hne : ∀ a,0<(ea a).length)
    (rd : Procedure (fun p : A×W=>ea p.1++p.2) (prodCode ea (id : W→W)) id)
    (g : S→A→S) (op : Procedure (prodCode es ea) es (fun x=>g x.1 x.2)) :
    Procedure (prodCode (fun xs : List A=>xs.flatMap ea) es) (prodCode (fun xs : List A=>xs.flatMap ea) es)
      (next g) := by
  let raw := fun xs : List A=>xs.flatMap ea
  let state := prodCode raw es
  let fst := Procedure.first raw es
  let snd := Procedure.second raw es
  let pieces := (split ea a₀ rd).comp fst
  let hd := (Procedure.first ea raw).comp pieces
  let tl := (Procedure.second ea raw).comp pieces
  let moved := tl.pair (op.comp (snd.pair hd))
  let isNil := Procedure.isEmpty.comp (fst.result (ec:=id) (fun _=>rfl))
  let tagged := isNil.pair (Procedure.identity state)
  exact ((Procedure.choose moved (Procedure.identity state)).comp tagged).congrFun (by
    rintro ⟨l,s⟩
    cases l with
    | nil => rfl
    | cons a l =>
      have e : ea a ≠ [] := by intro he; have h := hne a; simp [he] at h
      cases ha : ea a with
      | nil => contradiction
      | cons b w => simp [tagged,isNil,moved,tl,hd,pieces,snd,fst,raw,ha,Function.comp_def,next])

private theorem nextIter {A S : Type} (g : S→A→S) (i : ℕ) (l : List A) (s : S) :
    (next g)^[i] (l,s)=(l.drop i,(l.take i).foldl g s) := by
  induction i generalizing l s with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases l with
    | nil => simpa [next] using ih [] s
    | cons a l => simpa [next] using ih l (g s a)

end
end PackingStreams

open PackingStreams

theorem solution {A S : Type} (ea : A → List Bool) (es : S → List Bool) (a₀ : A)
    (hne : ∀ a, 0 < (ea a).length)
    (read : Procedure (fun p : A × List Bool => ea p.1 ++ p.2)
      (prodCode ea (id : List Bool → List Bool)) id)
    (g : S → A → S) (step : Procedure (prodCode es ea) es (fun x => g x.1 x.2))
    (q : Polynomial ℕ)
    (hg : ∀ (xs : List A) (s : S) (i : ℕ),
      (es ((xs.take i).foldl g s)).length ≤ q.eval ((xs.flatMap ea).length + (es s).length)) :
    Nonempty (Procedure (prodCode (fun xs : List A => xs.flatMap ea) es) es
      (fun x : List A × S => x.1.foldl g x.2)) := by
  let raw := fun xs : List A=>xs.flatMap ea
  let rep := (nextP ea es a₀ hne read g step).iterate (2*Polynomial.X+q+1) (by
    rintro n ⟨xs,s⟩ i hi
    rw [nextIter]
    have hh := hg xs s i
    have hl : (raw (xs.drop i)).length ≤ (raw xs).length := by
      have he := congrArg (fun l : List A=>(l.flatMap ea).length) (List.take_append_drop i xs)
      simp only [List.flatMap_append,List.length_append] at he
      dsimp [raw]; omega
    have hm := Procedure.eval_nat_mono q (show (raw xs).length+(es s).length ≤
        n+(prodCode raw es (xs,s)).length by simp [prodCode,pairBits_length]; omega)
    simp only [prodCode,pairBits_length,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
      Polynomial.eval_X,Polynomial.eval_one] at *
    change 2*(raw (xs.drop i)).length+(es ((xs.take i).foldl g s)).length+1 ≤ _
    dsimp only [raw] at *
    omega)
  let fst := Procedure.first raw es
  let start := (Procedure.length.comp (fst.result (ec:=id) (fun _=>rfl))).pair (Procedure.identity (prodCode raw es))
  refine ⟨((Procedure.second raw es).comp (rep.comp start)).congrFun ?_⟩
  rintro ⟨xs,s⟩
  change ((next g)^[ (raw xs).length ] (xs,s)).2=xs.foldl g s
  rw [nextIter]
  have hlen : ∀ l : List A,l.length ≤ (raw l).length := by
    intro l; induction l with
    | nil => simp [raw]
    | cons a l ih =>
      have h := hne a
      change l.length+1 ≤ (ea a++raw l).length
      rw [List.length_append]; omega
  simp [List.take_of_length_le (hlen xs)]
