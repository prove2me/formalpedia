-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.padded_parallel_alternation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:47:03.836204+00:00
-- url     : https://prove2.me/submissions/470d4ae4-1bb5-4936-888a-b38686844a2c

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.QuantifierProduct

/-- One quantified block, using the same polarity convention as AltLen. -/
def Q (b : Bool) (α : Type) (P : α → Prop) : Prop :=
  if b then ∃ x,P x else ∀ x,P x

theorem q_surjective (b : Bool) {α β : Type} (f : α → β) (hf : Function.Surjective f)
    (P : β → Prop) : Q b α (fun x => P (f x)) ↔ Q b β P := by
  cases b with
  | false =>
    simp only [Q,Bool.false_eq_true,↓reduceIte]
    exact ⟨fun h y => let ⟨x,hx⟩ := hf y; hx ▸ h x,fun h x => h (f x)⟩
  | true =>
    simp only [Q,↓reduceIte]
    constructor
    · exact fun ⟨x,hx⟩ => ⟨f x,hx⟩
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := hf y
      exact ⟨x,hy⟩

theorem q_forall_product (b : Bool) {J : Type} (X : J → Type)
    (hne : ∀ j,Nonempty (X j)) (P : ∀ j,X j → Prop) :
    (∀ j,Q b (X j) (P j)) ↔ Q b (∀ j,X j) (fun f => ∀ j,P j (f j)) := by
  classical
  cases b with
  | false =>
    simp only [Q,Bool.false_eq_true,↓reduceIte]
    constructor
    · exact fun h f j => h j (f j)
    · intro h j x
      let f : ∀ k,X k := fun k => if hk : k=j then hk.symm ▸ x else Classical.choice (hne k)
      simpa [f] using h f j
  | true =>
    simp only [Q,↓reduceIte]
    constructor
    · intro h
      choose f hf using h
      exact ⟨f,hf⟩
    · exact fun ⟨f,hf⟩ j => ⟨f j,hf j⟩

abbrev ExactWord (n : ℕ) := {w : Word // w.length=n}

def defaultWord (n : ℕ) : ExactWord n := ⟨List.replicate n false,by simp⟩

def pack {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (v : ∀ j,ExactWord (a j)) : Word :=
  (List.ofFn (fun j => (v j).val ++ List.replicate (B-a j) false)).flatten

theorem padded_length {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (hab : ∀ j,a j≤B)
    (v : ∀ j,ExactWord (a j)) (j : Fin N) :
    ((v j).val ++ List.replicate (B-a j) false).length=B := by
  simp only [List.length_append,List.length_replicate,(v j).property]
  have hj := hab j
  omega

theorem pack_length {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (hab : ∀ j,a j≤B)
    (v : ∀ j,ExactWord (a j)) : (pack a B v).length=N*B := by
  simp only [pack,List.length_flatten,List.map_ofFn]
  change (List.ofFn (fun j : Fin N => ((v j).val ++ List.replicate (B-a j) false).length)).sum=N*B
  simp_rw [padded_length a B hab v]
  simp

private theorem chunk_flatten (X : List Word) (B j : ℕ) (hj : j<X.length)
    (hlen : ∀ w∈X,w.length=B) :
    (X.flatten.drop (j*B)).take B=X.getD j [] := by
  induction X generalizing j with
  | nil => simp at hj
  | cons a X ih =>
    have ha := hlen a List.mem_cons_self
    cases j with
    | zero => simpa [ha] using (show ((a++X.flatten).take a.length)=a by simp)
    | succ j =>
      have hh := ih j (by simpa using hj) (fun w hw => hlen w (List.mem_cons_of_mem a hw))
      have he : a.drop (j*B+B)=[] := List.drop_eq_nil_iff.mpr (by omega)
      simpa [Nat.succ_mul,List.drop_append,ha,Nat.add_sub_cancel,he] using hh

theorem project_pack {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (hab : ∀ j,a j≤B)
    (v : ∀ j,ExactWord (a j)) (j : Fin N) :
    ((pack a B v).drop (j.val*B)).take (a j)=(v j).val := by
  have hh := chunk_flatten
    (List.ofFn (fun k => (v k).val ++ List.replicate (B-a k) false)) B j.val
    (by simpa using j.isLt) (by
      intro w hw
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hw
      exact padded_length a B hab v k)
  have hd : (List.ofFn (fun k => (v k).val ++ List.replicate (B-a k) false)).getD j.val []=
      (v j).val ++ List.replicate (B-a j) false := by
    rw [List.getD_eq_getElem _ _ (by simpa using j.isLt)]
    simp
  rw [hd] at hh
  have ht := congrArg (List.take (a j)) hh
  simp only [List.take_take,Nat.min_eq_left (hab j)] at ht
  simpa only [pack,← (v j).property,List.take_left] using ht

def project {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (hab : ∀ j,a j≤B)
    (w : ExactWord (N*B)) (j : Fin N) : ExactWord (a j) :=
  ⟨(w.val.drop (j.val*B)).take (a j),by
    have hh : (j.val+1)*B≤N*B := Nat.mul_le_mul_right B (Nat.succ_le_of_lt j.isLt)
    simp only [List.length_take,List.length_drop,w.property]
    apply Nat.min_eq_left
    have hj := hab j
    have hh' : j.val*B+B≤N*B := by simpa [Nat.add_mul] using hh
    omega⟩

theorem project_surjective {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (hab : ∀ j,a j≤B) :
    Function.Surjective (project a B hab) := by
  intro v
  refine ⟨⟨pack a B v,pack_length a B hab v⟩,?_⟩
  funext j
  apply Subtype.ext
  exact project_pack a B hab v j

theorem word_quantifier_product {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (hab : ∀ j,a j≤B)
    (b : Bool) (P : ∀ j,ExactWord (a j) → Prop) :
    (∀ j,Q b (ExactWord (a j)) (P j)) ↔
      Q b (ExactWord (N*B)) (fun w => ∀ j,P j (project a B hab w j)) := by
  exact (q_forall_product b _ (fun j => ⟨defaultWord (a j)⟩) P).trans
    (q_surjective b (project a B hab) (project_surjective a B hab) (fun v => ∀ j,P j (v j))).symm

end StudentTeacher976.Adaptivity.QuantifierProduct
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.QuantifierProduct

 theorem q_congr (b : Bool) {α : Type} (P P' : α → Prop) (h : ∀ x,P x↔P' x) :
     Q b α P ↔ Q b α P' := by
   cases b <;> simp only [Q,Bool.false_eq_true,↓reduceIte]
   · exact forall_congr' h
   · exact exists_congr h

 theorem altLen_cons_Q (n : ℕ) (ns : List ℕ) (b : Bool) (P : List Word → Prop) :
     AvgPHETH.AltLen (n::ns) b P ↔
       Q b (ExactWord n) (fun w => AvgPHETH.AltLen ns (!b) (fun ws => P (w.val::ws))) := by
   cases b with
   | false =>
     simp only [AvgPHETH.AltLen,Q,Bool.false_eq_true,↓reduceIte,Bool.not_false]
     exact ⟨fun h w => h w.val w.property,fun h w hw => h ⟨w,hw⟩⟩
   | true =>
     simp only [AvgPHETH.AltLen,Q,↓reduceIte,Bool.not_true]
     exact ⟨fun ⟨w,hw,h⟩ => ⟨⟨w,hw⟩,h⟩,fun ⟨w,h⟩ => ⟨w.val,w.property,h⟩⟩

def projectMoves (bs : List ℕ) (ys : List Word) (j : ℕ) : List Word :=
  List.zipWith (fun B w => (w.drop (j*B)).take B) bs ys

theorem altLen_forall_fin (N : ℕ) (bs : List ℕ) (b : Bool) (V : Fin N → List Word → Prop) :
    (∀ j,AvgPHETH.AltLen bs b (V j)) ↔
      AvgPHETH.AltLen (bs.map (fun B => N*B)) b
        (fun ys => ∀ j,V j (projectMoves bs ys j.val)) := by
  induction bs generalizing b V with
  | nil => simp [AvgPHETH.AltLen,projectMoves]
  | cons B bs ih =>
    let a : Fin N → ℕ := fun _ => B
    have hab : ∀ j,a j≤B := fun _ => le_rfl
    calc
      (∀ j,AvgPHETH.AltLen (B::bs) b (V j)) ↔
          ∀ j,Q b (ExactWord B)
            (fun w => AvgPHETH.AltLen bs (!b) (fun xs => V j (w.val::xs))) :=
        forall_congr' (fun j => altLen_cons_Q B bs b (V j))
      _ ↔ Q b (ExactWord (N*B)) (fun w => ∀ j,
          AvgPHETH.AltLen bs (!b) (fun xs => V j ((project a B hab w j).val::xs))) :=
        word_quantifier_product a B hab b _
      _ ↔ Q b (ExactWord (N*B)) (fun w =>
          AvgPHETH.AltLen (bs.map (fun B => N*B)) (!b)
            (fun xs => ∀ j,V j ((project a B hab w j).val::projectMoves bs xs j.val))) :=
        q_congr b _ _ (fun w => ih (!b) (fun j xs => V j ((project a B hab w j).val::xs)))
      _ ↔ AvgPHETH.AltLen ((B::bs).map (fun B => N*B)) b
          (fun ys => ∀ j,V j (projectMoves (B::bs) ys j.val)) := by
        simpa only [List.map_cons,projectMoves,List.zipWith_cons_cons,project,a] using
          (altLen_cons_Q (N*B) (bs.map (fun B => N*B)) b
            (fun ys => ∀ j,V j (projectMoves (B::bs) ys j.val))).symm

end StudentTeacher976.Adaptivity.QuantifierProduct
end

section
set_option autoImplicit false
open QAdvFew.PoQOracle
namespace StudentTeacher976.Adaptivity
private theorem extend_word (n m : ℕ) (hnm : n ≤ m) (u : Word) (hu : u.length = n) :
    ∃ w : Word, w.length = m ∧ w.take n = u := by
  refine ⟨u ++ List.replicate (m - n) false, ?_, ?_⟩
  · simp [hu]; omega
  · rw [← hu, List.take_left]

 theorem altLen_trim {short long : List ℕ} (hrel : List.Forall₂ (· ≤ ·) short long)
    (start : Bool) (P : List Word → Prop) :
    AvgPHETH.AltLen long start
        (fun ys => P (List.zipWith (fun n w => w.take n) short ys)) ↔
      AvgPHETH.AltLen short start P := by
  induction hrel generalizing start P with
  | nil => rfl
  | @cons n m ns ms hnm htail ih =>
    cases start with
    | true =>
      change (∃ w : Word, w.length = m ∧ AvgPHETH.AltLen ms false
        (fun ys => P (w.take n :: List.zipWith (fun n w => w.take n) ns ys))) ↔
        ∃ u : Word, u.length = n ∧ AvgPHETH.AltLen ns false (fun ys => P (u :: ys))
      constructor
      · rintro ⟨w, hw, hrec⟩
        refine ⟨w.take n, by simp [hw, Nat.min_eq_left hnm], ?_⟩
        exact (ih false (fun ys => P (w.take n :: ys))).mp hrec
      · rintro ⟨u, hu, hrec⟩
        obtain ⟨w, hw, ht⟩ := extend_word n m hnm u hu
        refine ⟨w, hw, ?_⟩
        rw [ht]
        exact (ih false (fun ys => P (u :: ys))).mpr hrec
    | false =>
      change (∀ w : Word, w.length = m → AvgPHETH.AltLen ms true
        (fun ys => P (w.take n :: List.zipWith (fun n w => w.take n) ns ys))) ↔
        ∀ u : Word, u.length = n → AvgPHETH.AltLen ns true (fun ys => P (u :: ys))
      constructor
      · intro h u hu
        obtain ⟨w, hw, ht⟩ := extend_word n m hnm u hu
        have hrec := h w hw
        rw [ht] at hrec
        exact (ih true (fun ys => P (u :: ys))).mp hrec
      · intro h w hw
        have hrec := h (w.take n) (by simp [hw, Nat.min_eq_left hnm])
        exact (ih true (fun ys => P (w.take n :: ys))).mpr hrec


end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.QuantifierProduct

theorem altLen_forall_fin_padded (N : ℕ) (short : Fin N → List ℕ) (long : List ℕ)
    (hrel : ∀ j,List.Forall₂ (·≤·) (short j) long) (b : Bool)
    (V : Fin N → List Word → Prop) :
    (∀ j,AvgPHETH.AltLen (short j) b (V j)) ↔
      AvgPHETH.AltLen (long.map (fun B => N*B)) b
        (fun ys => ∀ j,V j (List.zipWith (fun n w => w.take n) (short j)
          (projectMoves long ys j.val))) := by
  exact (forall_congr' (fun j => (altLen_trim (hrel j) b (V j)).symm)).trans
    (altLen_forall_fin N long b (fun j ws =>
      V j (List.zipWith (fun n w => w.take n) (short j) ws)))

end StudentTeacher976.Adaptivity.QuantifierProduct
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open QuantifierProduct

theorem solution (N : ℕ) (short : Fin N → List ℕ) (long : List ℕ)
    (hrel : ∀ j,List.Forall₂ (·≤·) (short j) long) (b : Bool)
    (V : Fin N → List Word → Prop) :
    (∀ j,AvgPHETH.AltLen (short j) b (V j)) ↔
      AvgPHETH.AltLen (long.map (fun B => N*B)) b
        (fun ys => ∀ j,V j (List.zipWith (fun n w => w.take n) (short j)
          (List.zipWith (fun B w => (w.drop (j.val*B)).take B) long ys))) := by
  simpa only [projectMoves] using altLen_forall_fin_padded N short long hrel b V
end
