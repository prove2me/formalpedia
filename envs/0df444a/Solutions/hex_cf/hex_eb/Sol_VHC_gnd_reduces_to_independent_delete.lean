-- Prove2me | solution 1 for VHC.gnd_reduces_to_independent_delete
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T02:59:10.160358+00:00
-- url     : https://prove2.me/submissions/e03b664d-deed-44b1-a451-8b305eaf80e5

import Theorems.hex_0c.hex_a5.Thm_VHC_gnd_independent_delete_correct
import Theorems.hex_f7.hex_65.Thm_VHC_gnd_independent_delete_encoding_polytime
import Definitions.hex_dc.hex_7d.Def_VHC_Elections


namespace VHC.Parse

/-- A prefix parser consumes one codeword and returns the unconsumed suffix. -/
structure Parser (α : Type) [Code α] where
  read : List Sym → Option (α × List Sym)
  spec : ∀ s x t, read s = some (x,t) ↔ s = Code.code x ++ t

def natRead : List Sym → Option (ℕ × List Sym)
  | .stop :: t => some (0,t)
  | .one :: s => (natRead s).map fun p => (p.1 + 1,p.2)
  | _ => none

private theorem natCodeSucc (n : ℕ) :
    Code.code (n+1) = Sym.one :: Code.code n := by
  change (List.replicate (n+1) Sym.one ++ [Sym.stop]) = _
  rw [List.replicate_succ]
  rfl

@[simp] private theorem codeZero : Code.code (0 : ℕ) = [Sym.stop] := rfl

@[simp] private theorem codeNil {α : Type} [Code α] : Code.code ([] : List α) = [Sym.nil] := rfl

def natParser : Parser ℕ where
  read := natRead
  spec := by
    intro s
    induction s with
    | nil => intro n t; cases n <;> simp [natRead,natCodeSucc]
    | cons a s ih =>
      intro n t
      cases a <;> cases n <;>
        simp [natRead,natCodeSucc,Option.map_eq_some_iff,Prod.exists,ih]

def prodParser {α β : Type} [Code α] [Code β] (p : Parser α) (q : Parser β) :
    Parser (α × β) where
  read s := do
    let (a,t) ← p.read s
    let (b,u) ← q.read t
    return ((a,b),u)
  spec := by
    rintro s ⟨a,b⟩ u
    change _ ↔ s = (Code.code a ++ Code.code b) ++ u
    simp [Option.bind_eq_some_iff, Prod.exists, p.spec, q.spec,List.append_assoc]

/-- Fuel counts available list constructors, one input symbol per constructor. -/
def listRead {α : Type} [Code α] (p : Parser α) :
    ℕ → List Sym → Option (List α × List Sym)
  | 0, _ => none
  | _+1, .nil :: t => some ([],t)
  | n+1, .cons :: s => do
    let (x,t) ← p.read s
    let (xs,u) ← listRead p n t
    return (x::xs,u)
  | _+1, _ => none

private theorem listCodeCons {α : Type} [Code α] (x : α) (xs : List α) :
    Code.code (x::xs) = Sym.cons :: (Code.code x ++ Code.code xs) := by
  change ((x::xs).flatMap _ ++ [Sym.nil]) = _
  simp [List.append_assoc]
  rfl

private theorem listSpec {α : Type} [Code α] (p : Parser α) (fuel : ℕ) :
    ∀ s : List Sym, s.length < fuel → ∀ xs t,
      listRead p fuel s = some (xs,t) ↔ s = Code.code xs ++ t := by
  induction fuel with
  | zero => simp
  | succ n ih =>
    intro s h xs t
    cases s with
    | nil => cases xs <;> simp [listRead,listCodeCons]
    | cons a s =>
      cases a <;> cases xs <;> simp [listRead,listCodeCons,Option.bind_eq_some_iff,Prod.exists,p.spec]
      rename_i x xs
      constructor
      · rintro ⟨u,rfl,hu⟩
        have hl : u.length < n := by simp at h <;> omega
        rw [(ih u hl _ _).mp hu]
      · rintro rfl
        refine ⟨_,rfl,?_⟩
        apply (ih _ (by simp at h ⊢ <;> omega) _ _).mpr
        rfl

def listParser {α : Type} [Code α] (p : Parser α) : Parser (List α) where
  read s := listRead p (s.length+1) s
  spec s := listSpec p _ s (by omega)

/-- Accept only complete codes, rejecting trailing junk. -/
def decode {α : Type} [Code α] (p : Parser α) (s : List Sym) : Option α :=
  match p.read s with
  | some (a,[]) => some a
  | _ => none

theorem decode_spec {α : Type} [Code α] (p : Parser α) (s : List Sym) (a : α) :
    decode p s = some a ↔ s = Code.code a := by
  have h := p.spec s a []
  simp only [List.append_nil] at h
  rw [← h]
  unfold decode
  cases e : p.read s with
  | none => simp
  | some v => obtain ⟨x,t⟩ := v; cases t <;> simp

/-- A total implementation of a map on encoded instances. -/
def liftCode {α β : Type} [Code α] [Code β] (p : Parser α) (f : α → β)
    (s : List Sym) : List Sym :=
  ((decode p s).map fun x => Code.code (f x)).getD []

theorem lift_valid {α β : Type} [Code α] [Code β] (p : Parser α) (f : α → β) (x : α) :
    liftCode p f (Code.code x) = Code.code (f x) := by
  simp [liftCode,(decode_spec p _ x).mpr rfl]

theorem lift_invalid {α β : Type} [Code α] [Code β] (p : Parser α) (f : α → β)
    (s : List Sym) (h : ¬ ∃ x : α, s = Code.code x) : liftCode p f s = [] := by
  cases e : decode p s with
  | none => simp [liftCode,e]
  | some x => exact (h ⟨x,(decode_spec p s x).mp e⟩).elim

theorem encoded_reduction_iff {α β : Type} [Code α] [Code β]
    (p : Parser α) (g : α → β) :
    (∃ f : List Sym → List Sym, CookPvsNP.PolyTimeComputable f ∧
      (∀ x : α, f (Code.code x) = Code.code (g x)) ∧
      (∀ s, (¬ ∃ x : α, s = Code.code x) → f s = [])) ↔
        CookPvsNP.PolyTimeComputable (liftCode p g) := by
  constructor
  · rintro ⟨f,hp,hv,hi⟩
    have he : f = liftCode p g := by
      funext s
      by_cases h : ∃ x : α, s = Code.code x
      · obtain ⟨x,rfl⟩ := h
        rw [hv,lift_valid]
      · rw [hi s h,lift_invalid _ _ _ h]
    exact he ▸ hp
  · intro hp
    exact ⟨_,hp,lift_valid p g,lift_invalid p g⟩

def memberAddParser : Parser (List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ) :=
  let ns := listParser natParser
  let edge := prodParser natParser natParser
  prodParser ns (prodParser ns (prodParser (listParser edge) edge))

end VHC.Parse


namespace VHC.DeleteReduction
abbrev Graph := List ℕ × List (ℕ × ℕ) × ℕ × ℕ
private def parser : Parse.Parser Graph :=
  let n := Parse.natParser
  Parse.prodParser (Parse.listParser n) (Parse.prodParser (Parse.listParser (Parse.prodParser n n)) (Parse.prodParser n n))

private theorem inj {a b : Graph} (h : Code.code a=Code.code b) : a=b :=
  Option.some.inj (((Parse.decode_spec parser _ a).2 rfl).symm.trans ((Parse.decode_spec parser _ b).2 h))

private theorem empty_invalid (x : Graph) : ([] : List Sym) ≠ Code.code x := by
  rcases x with ⟨V,E,k,p⟩
  simp [Code.code]

theorem reduction : CookPvsNP.PolyReducible (langOf GNodeDeletion) (langOf ISMemberDelete) := by
  obtain ⟨f,hf,yes,no⟩ := gnd_independent_delete_encoding_polytime
  refine ⟨f,hf,?_⟩
  intro w
  by_cases hw : ∃ x : Graph, w=Code.code x
  · obtain ⟨⟨V,E,k,l⟩,rfl⟩ := hw
    rw [yes]
    have typed (g : Graph) (P : Graph → Prop) : Code.code g∈langOf P ↔ P g := by
      constructor
      · rintro ⟨x,hx,eq⟩; exact inj eq ▸ hx
      · intro h; exact ⟨g,h,rfl⟩
    rw [typed,typed]
    exact gnd_independent_delete_correct V E k l
  · rw [no w hw]
    constructor
    · rintro ⟨x,_,eq⟩; exact (hw ⟨x,eq⟩).elim
    · rintro ⟨x,_,eq⟩; exact (empty_invalid x eq).elim
end VHC.DeleteReduction

open CookPvsNP VHC
theorem solution : CookPvsNP.PolyReducible (langOf GNodeDeletion) (langOf ISMemberDelete) := VHC.DeleteReduction.reduction
