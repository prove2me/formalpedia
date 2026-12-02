-- Prove2me | solution 1 for BoundedPrimalTreewidthLogDegreeIPS.bounded_primal_treewidth_log_degree_ips
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-01T11:54:18.608751+00:00
-- url     : https://prove2.me/submissions/0ea04b9d-b54c-4bfe-b3ee-7b9954357037

import Definitions.hex_98.hex_6f.Def_Def_BoundedPrimalTreewidthLogDegreeIPS
import Mathlib.Data.Finset.Card
import Mathlib.RingTheory.MvPolynomial.Basic

-- Source module: PrimalRegions
noncomputable section
open Classical
namespace BoundedPrimalTreewidthLogDegreeIPS.Sep
variable {n : ℕ}
abbrev Tree (n : ℕ) := DecompositionTree n
abbrev SetV (n : ℕ) := Finset (Fin n)

def children : Tree n → List (Tree n) | .leaf _ => [] | .unary _ t => [t] | .binary _ l r => [l,r]
def vertices (t : Tree n) : SetV n := Finset.univ.filter fun x => variableOccurs x t
@[simp] theorem mem_vertices {x : Fin n} {t : Tree n} : x∈vertices t ↔ variableOccurs x t := by simp [vertices]

theorem root_mem (t : Tree n) : rootBag t ∈ treeBags t := by cases t <;> simp [rootBag,treeBags]

theorem bag_cases {t : Tree n} {b : SetV n} : b∈treeBags t ↔ b=rootBag t ∨ ∃ c∈children t,b∈treeBags c := by
  cases t <;> simp [treeBags,rootBag,children,or_assoc]

theorem child_vertices {t c : Tree n} (hc : c∈children t) : vertices c ⊆ vertices t := by
  intro x hx; obtain ⟨b,hb,hx⟩ := mem_vertices.mp hx; exact mem_vertices.mpr ⟨b,bag_cases.mpr (.inr ⟨c,hc,hb⟩),hx⟩

theorem bag_vertices {t : Tree n} {b : SetV n} (h : b∈treeBags t) : b⊆vertices t := fun _ hx => mem_vertices.mpr ⟨b,h,hx⟩

theorem child_run {t c : Tree n} {x : Fin n} (h : runningIntersection x t) (hc : c∈children t) : runningIntersection x c := by
  cases t with
  | leaf => simp [children] at hc
  | unary b t => simp [children] at hc; subst c; exact h.1
  | binary b l r => simp [children] at hc; rcases hc with rfl|rfl; exact h.1; exact h.2.1

theorem child_boundary {t c : Tree n} {x : Fin n} (h : runningIntersection x t) (hc : c∈children t)
    (hx : x∈vertices c) (hr : x∈rootBag t) : x∈rootBag c := by
  have hv := mem_vertices.mp hx
  cases t with
  | leaf => simp [children] at hc
  | unary b q => simp [children] at hc; subst c; exact h.2 hv hr
  | binary b l r => simp [children] at hc; rcases hc with rfl|rfl; exact h.2.2.2.1 hv hr; exact h.2.2.2.2 hv hr

theorem child_overlap {t c d : Tree n} {x : Fin n} (h : runningIntersection x t) (hc : c∈children t) (hd : d∈children t) (hne : c≠d)
    (hx : x∈vertices c) (hy : x∈vertices d) : x∈rootBag t := by
  have hv := mem_vertices.mp hx; have hw := mem_vertices.mp hy
  cases t with
  | leaf => simp [children] at hc
  | unary b q => simp [children] at hc hd; exact (hne (hc.trans hd.symm)).elim
  | binary b l r => simp [children] at hc hd; rcases hc with rfl|rfl <;> rcases hd with rfl|rfl
                    · exact (hne rfl).elim
                    · exact h.2.2.1 hv hw
                    · exact h.2.2.1 hw hv
                    · exact (hne rfl).elim

def area (A E B : SetV n) := (A ∩ E) \ B
@[simp] theorem mem_area {x : Fin n} {A E B : SetV n} : x∈area A E B ↔ x∈A ∧ x∈E ∧ x∉B := by simp [area,and_assoc]
theorem area_mono (A B : SetV n) {E H : SetV n} (h : E⊆H) : area A E B⊆area A H B := fun _ hx => (mem_area.mpr ⟨(mem_area.mp hx).1,h (mem_area.mp hx).2.1,(mem_area.mp hx).2.2⟩)

structure Pieces (A B : SetV n) where
  parts : Finset (SetV n)
  bound : ∀ C ∈ parts, C.card ≤ A.card / 2
  inside : ∀ C ∈ parts, C ⊆ A \ B
  apart : ∀ C ∈ parts, ∀ H ∈ parts, C≠H → Disjoint C H

def Covers {A B : SetV n} (p : Pieces A B) (E : SetV n) := ∃ C ∈ p.parts,area A E B⊆C

theorem Covers.mono {A B E H : SetV n} {p : Pieces A B} (h : Covers p H) (s : E⊆H) : Covers p E := by
  obtain ⟨c,hc,hi⟩ := h; exact ⟨c,hc,(area_mono _ _ s).trans hi⟩

def HasSplit (A O : SetV n) (t : Tree n) := ∃ B∈treeBags t, ∃ p : Pieces A B, Covers p O ∧ ∀ b∈treeBags t,Covers p b

theorem light_complement {A E H : SetV n} (he : E⊆A) (hh : H⊆A) (dis : Disjoint E H) (big : A.card/2 < H.card) : E.card ≤ A.card/2 := by
  have h := Finset.card_le_card (Finset.union_subset he hh); rw [Finset.card_union_of_disjoint dis] at h; omega

end BoundedPrimalTreewidthLogDegreeIPS.Sep

-- Source module: PrimalCentroid
noncomputable section
open Classical
namespace BoundedPrimalTreewidthLogDegreeIPS.Sep
variable {n : ℕ}

private abbrev Sub (t : Tree n) := ↥(children t).toFinset
def side (t : Tree n) (O : SetV n) : Option (Sub t) → SetV n
  | none => O | some c => vertices c.val
private theorem sub_mem {t : Tree n} (c : Sub t) : c.val∈children t := List.mem_toFinset.mp c.property
private theorem overlap {t : Tree n} {O : SetV n} (ri : ∀x,runningIntersection x t) (bo : O ∩ vertices t ⊆ rootBag t)
    {i j : Option (Sub t)} (ne : i≠j) {x : Fin n} (hi : x∈side t O i) (hj : x∈side t O j) : x∈rootBag t := by
  cases i with
  | none => cases j with
            | none => exact (ne rfl).elim
            | some d => exact bo (Finset.mem_inter.mpr ⟨hi,child_vertices (sub_mem d) hj⟩)
  | some c => cases j with
              | none => exact bo (Finset.mem_inter.mpr ⟨hj,child_vertices (sub_mem c) hi⟩)
              | some d => exact child_overlap (ri x) (sub_mem c) (sub_mem d) (fun h=>ne (congrArg some (Subtype.ext h))) hi hj

private def others (t : Tree n) (O : SetV n) (c : Sub t) : SetV n :=
  rootBag t ∪ ((Finset.univ.erase (some c)).biUnion (side t O))
private theorem mem_others {t : Tree n} {O : SetV n} {c : Sub t} {x : Fin n} : x∈others t O c ↔
    x∈rootBag t ∨ ∃j,j≠some c ∧ x∈side t O j := by simp [others]

private theorem cut_step (A : SetV n) (t : Tree n)
    (ih : ∀ c∈children t, ∀ (O : SetV n), (∀x,runningIntersection x c) →
      O ∩ vertices c ⊆ rootBag c → (area A O (rootBag c)).card ≤ A.card/2 → HasSplit A O c)
    (O : SetV n) (ri : ∀x,runningIntersection x t) (bo : O ∩ vertices t ⊆ rootBag t)
    (light : (area A O (rootBag t)).card ≤ A.card/2) : HasSplit A O t := by
  let R := rootBag t
  by_cases heavy : ∃ c : Sub t, A.card/2 < (area A (vertices c.val) R).card
  · obtain ⟨c,hc⟩ := heavy
    let U := others t O c
    have enter {x : Fin n} (hu : x∈U) (hv : x∈vertices c.val) : x∈R := by
      rcases mem_others.mp hu with h|⟨j,hj,hv'⟩; exact h; exact overlap ri bo hj hv' (show x∈side t O (some c) from hv)
    have hb : U ∩ vertices c.val ⊆ rootBag c.val := by
      intro x hx; obtain ⟨hu,hv⟩ := Finset.mem_inter.mp hx; exact child_boundary (ri x) (sub_mem c) hv (enter hu hv)
    have hl : (area A U (rootBag c.val)).card ≤ A.card/2 := by
      apply light_complement (fun _ h=>(mem_area.mp h).1) (fun _ h=>(mem_area.mp h).1) _ hc
      apply Finset.disjoint_left.mpr; intro x hu hv; exact (mem_area.mp hv).2.2 (enter (mem_area.mp hu).2.1 (mem_area.mp hv).2.1)
    obtain ⟨B,hB,p,outside,inside⟩ := ih c.val (sub_mem c) U (fun x=>child_run (ri x) (sub_mem c)) hb hl
    have otherCovers {j : Option (Sub t)} (hne : j≠some c) : Covers p (side t O j) := outside.mono (fun _ h => mem_others.mpr (.inr ⟨j,hne,h⟩))
    refine ⟨B,bag_cases.mpr (.inr ⟨c.val,sub_mem c,hB⟩),p,otherCovers (j:=none) (by simp),?_⟩
    intro b h; rcases bag_cases.mp h with rfl|⟨d,hd,hh⟩
    · exact outside.mono (fun _ hx=>mem_others.mpr (.inl hx))
    · let j : Sub t := ⟨d,List.mem_toFinset.mpr hd⟩
      by_cases eq : j=c
      · have he : d=c.val := congrArg Subtype.val eq; subst d; exact inside _ hh
      · exact (otherCovers (j:=some j) (fun e=>eq (Option.some.inj e))).mono (bag_vertices hh)
  · let region (j : Option (Sub t)) := area A (side t O j) R
    let family := Finset.univ.image region
    have own (j : Option (Sub t)) : region j∈family := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    let p : Pieces A R := {
      parts := family
      bound := by
        rintro _ h; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h; cases j with
        | none => exact light
        | some c => exact le_of_not_gt (fun h=>heavy ⟨c,h⟩)
      inside := by
        rintro _ h; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h; intro x hx; exact Finset.mem_sdiff.mpr ⟨(mem_area.mp hx).1,(mem_area.mp hx).2.2⟩
      apart := by
        rintro _ h _ hh ne; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hh
        apply Finset.disjoint_left.mpr; intro x hi hj
        exact (mem_area.mp hi).2.2 (overlap ri bo (fun h=>ne (congrArg region h)) (mem_area.mp hi).2.1 (mem_area.mp hj).2.1) }
    have covers (j : Option (Sub t)) : Covers p (side t O j) := ⟨region j,own j,Finset.Subset.rfl⟩
    refine ⟨R,root_mem t,p,covers none,?_⟩
    intro b h; rcases bag_cases.mp h with rfl|⟨c,hc,hh⟩
    · refine ⟨region none,own none,?_⟩; intro x hx; exact ((mem_area.mp hx).2.2 (mem_area.mp hx).2.1).elim
    · exact (covers (some ⟨c,List.mem_toFinset.mpr hc⟩)).mono (bag_vertices hh)

theorem split_with_outside (A : SetV n) (t : Tree n) : ∀ O, (∀x,runningIntersection x t) → O ∩ vertices t ⊆ rootBag t →
    (area A O (rootBag t)).card ≤ A.card/2 → HasSplit A O t := by
  induction t with
  | leaf b => apply cut_step; simp [children]
  | unary b c ih => apply cut_step; intro d hd; simp [children] at hd; subst d; exact ih
  | binary b l r il ir => apply cut_step; intro d hd; simp [children] at hd; rcases hd with rfl|rfl; exact il; exact ir

theorem separator {φ : CNF n} {w : ℕ} {t : Tree n} (dec : IsPrimalTreeDecomposition φ w t) (A : SetV n) :
    ∃ B : SetV n, B.card ≤ w+1 ∧ ∃ p : Pieces A B, ∀ j : Fin φ.length,Covers p (clauseVariables (φ.get j)) := by
  obtain ⟨B,hB,p,_,hi⟩ := split_with_outside A t ∅ dec.2.2.1 (by simp) (by simp [area])
  refine ⟨B,dec.2.2.2.1 B hB,p,?_⟩; intro j
  obtain ⟨b,hb,hinc⟩ := dec.2.2.2.2 (φ.get j) (List.get_mem _ _)
  exact (hi b hb).mono hinc

end BoundedPrimalTreewidthLogDegreeIPS.Sep

-- Source module: PrimalExpr
noncomputable section
namespace BoundedPrimalTreewidthLogDegreeIPS.Sep
open MvPolynomial

inductive Expr (ι : Type*) where
  | input (i : ι) | one | add (a b : Expr ι) | mul (a b : Expr ι)
namespace Expr
variable {ι : Type*}
def poly : Expr ι → Poly ι | .input i => X i | .one => 1 | .add a b=>a.poly+b.poly | .mul a b=>a.poly*b.poly
def size : Expr ι → ℕ | .input _ | .one => 1 | .add a b | .mul a b => a.size+b.size+1

private def ok (k : ℕ) : Gate ι → Prop | .add i j | .mul i j => i<k ∧ j<k | _=>True
private def push (T : ArithmeticDAG ι) (g : Gate ι) (h : ok T.gates.length g) : ArithmeticDAG ι :=
 ⟨T.gates++[g],[],by
    intro k hk; by_cases h' : k<T.gates.length
    · rw [List.getElem?_append_left h']; exact T.referencesEarlier k h'
    · simp only [List.length_append,List.length_singleton] at hk; have he : k=T.gates.length := by omega
      subst k; rw [List.getElem?_concat_length]; cases g <;> exact h,
  by simp⟩

private theorem val_len (T : ArithmeticDAG ι) : (dagValues T (fun i=>X i : ι→Poly ι)).length = T.gates.length := by
  have hh (g : List (Gate ι)) (vs : List (Poly ι)) : (g.foldl (fun s e=>s++[gateValue (fun i=>X i) s e]) vs).length = vs.length+g.length := by
    induction g generalizing vs with
    | nil => simp
    | cons a l ih => simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil]; omega
  exact (hh _ []).trans (Nat.zero_add _)

private def Has (T : ArithmeticDAG ι) (v : Poly ι) := ∃ i,i<T.gates.length ∧ dagPoly T i=v
private structure Ext (T U : ArithmeticDAG ι) (k : ℕ) : Prop where
  length : U.gates.length=T.gates.length+k
  stable : ∀i,i<T.gates.length→dagPoly U i=dagPoly T i
private theorem Ext.keep {T U : ArithmeticDAG ι} {k : ℕ} {v : Poly ι} (e : Ext T U k) (h : Has T v) : Has U v := by
  obtain ⟨i,hi,hv⟩ := h; exact ⟨i,by rw [e.length]; omega,(e.stable _ hi).trans hv⟩
private theorem Ext.trans {T U V : ArithmeticDAG ι} {k l : ℕ} (e : Ext T U k) (f : Ext U V l) : Ext T V (k+l) :=
  ⟨by rw [f.length,e.length,Nat.add_assoc],fun i hi=>(f.stable i (by rw [e.length]; omega)).trans (e.stable i hi)⟩

private theorem emit (T : ArithmeticDAG ι) (g : Gate ι) (h : ok T.gates.length g) : ∃ U, Ext T U 1 ∧ Has U (gateValue (fun i=>X i) (dagValues T (fun i=>X i)) g) := by
  let U := push T g h
  have hlen : U.gates.length=T.gates.length+1 := by simp [U,push]
  have hv : dagValues U (fun i=>X i : ι→Poly ι) = dagValues T (fun i=>X i) ++ [gateValue (fun i=>X i) (dagValues T (fun i=>X i)) g] := by simp [U,push,dagValues,List.foldl_append]
  refine ⟨U,⟨hlen,?_⟩,T.gates.length,by omega,?_⟩
  · intro i hi; unfold dagPoly dagOutput; rw [hv]; unfold List.getD
    rw [List.getElem?_append_left (by rwa [val_len])]
  · unfold dagPoly dagOutput; rw [hv]; unfold List.getD; rw [←val_len T,List.getElem?_concat_length]; rfl

private theorem compile_into (x : Expr ι) (T : ArithmeticDAG ι) : ∃ U,Ext T U x.size ∧ Has U x.poly := by
  induction x generalizing T with
  | input i => exact emit T (.input i) trivial
  | one => exact emit T .one trivial
  | add a b ha hb =>
    obtain ⟨U,e,ah⟩ := ha T; obtain ⟨V,f,bh⟩ := hb U; obtain ⟨i,hi,hv⟩ := f.keep ah; obtain ⟨j,hj,hw⟩ := bh
    obtain ⟨W,g,h⟩ := emit V (.add i j) ⟨hi,hj⟩
    change Has W (dagPoly V i + dagPoly V j) at h; rw [hv,hw] at h; exact ⟨W,(e.trans f).trans g,h⟩
  | mul a b ha hb =>
    obtain ⟨U,e,ah⟩ := ha T; obtain ⟨V,f,bh⟩ := hb U; obtain ⟨i,hi,hv⟩ := f.keep ah; obtain ⟨j,hj,hw⟩ := bh
    obtain ⟨W,g,h⟩ := emit V (.mul i j) ⟨hi,hj⟩
    change Has W (dagPoly V i * dagPoly V j) at h; rw [hv,hw] at h; exact ⟨W,(e.trans f).trans g,h⟩

theorem compile (x : Expr ι) : ∃ c : ArithmeticDAG ι, ∃ o∈c.outputs, dagPoly c o=x.poly ∧ dagGateCount c=x.size := by
  let T : ArithmeticDAG ι := ⟨[],[],by simp,by simp⟩
  obtain ⟨U,e,i,hi,hv⟩ := compile_into x T
  let V : ArithmeticDAG ι := {U with outputs:=[i], outputsValid:=by simpa using hi}
  exact ⟨V,i,by simp [V],hv,by simpa [V,dagGateCount,T] using e.length⟩

end Expr
end BoundedPrimalTreewidthLogDegreeIPS.Sep

-- Source module: PrimalUnsolvable
noncomputable section
open Classical MvPolynomial
namespace BoundedPrimalTreewidthLogDegreeIPS.Sep
variable {n : ℕ}
abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Indices {n : ℕ} (φ : CNF n) := Finset (Fin φ.length)
def vars (φ : CNF n) (j : Fin φ.length) := clauseVariables (φ.get j)
def Violated (φ : CNF n) (j : Fin φ.length) (a : Bits n) := ∀ l∈φ.get j,a l.1= !l.2
def Agree (d : SetV n) (a b : Bits n) := ∀ i∈d,b i=a i
def Unsat (φ : CNF n) (J : Indices φ) (d : SetV n) (a : Bits n) := ∀ b,Agree d a b → ∃ j∈J,Violated φ j b

theorem eval_violated {φ : CNF n} {j : Fin φ.length} {a : Bits n} (h : MvPolynomial.eval (booleanPoint a) (cnfFalsity φ j) = 1) : Violated φ j a := by
  intro l hl; by_contra bad
  have hz : (MvPolynomial.eval (booleanPoint a)) (literalFalsity l) = 0 := by
    obtain ⟨v,b⟩ := l; cases b <;> cases he : a v <;> simp_all [literalFalsity,booleanPoint,CharTwo.add_self_eq_zero]
  have ht : (MvPolynomial.eval (booleanPoint a)) (cnfFalsity φ j) = 0 := by
    unfold cnfFalsity clauseFalsity; rw [eval_prod]; exact Finset.prod_eq_zero hl hz
  exact zero_ne_one (ht.symm.trans h)

theorem literal_var {φ : CNF n} {j : Fin φ.length} {l : Literal n} (h : l∈φ.get j) : l.1∈vars φ j := Finset.mem_image.mpr ⟨l,h,rfl⟩

theorem bad_subsystem {φ : CNF n} {J : Indices φ} {A B d : SetV n} {a b : Bits n}
    (p : Pieces A B) (covers : ∀ j : Fin φ.length,Covers p (vars φ j))
    (hu : Unsat φ J d a) (relevant : ∀ j∈J, vars φ j ⊆ d∪A) (ab : Agree d a b) :
    ∃ C∈p.parts, ∃ I : Indices φ, (∀ j∈I,vars φ j ⊆ (d∪(A∩B))∪C) ∧ Unsat φ I (d∪(A∩B)) b := by
  let E := d∪(A∩B)
  let family (c : p.parts) := J.filter (fun j=>vars φ j ⊆ E∪c.val)
  by_cases pos : ∃ c : p.parts, Unsat φ (family c) E b
  · obtain ⟨c,h⟩ := pos; exact ⟨c.val,c.property,family c,fun j hj=>(Finset.mem_filter.mp hj).2,h⟩
  · have sat (c : p.parts) : ∃ z : Bits n, Agree E b z ∧ ∀ j∈family c,¬Violated φ j z := by
      have hn : ¬Unsat φ (family c) E b := fun e=>pos ⟨c,e⟩
      simpa [Unsat,_root_.not_imp,not_and,not_exists] using hn
    choose f agree good using sat
    let g (x : Fin n) := if h : ∃ c : p.parts,x∈c.val then f h.choose x else b x
    have gd : Agree E b g := by
      intro x hx; unfold g; split <;> rename_i h
      · exact agree h.choose x hx
      · rfl
    have gc (c : p.parts) {x : Fin n} (hx : x∈c.val) : g x=f c x := by
      have hp : ∃ c : p.parts,x∈c.val := ⟨c,hx⟩
      have he : hp.choose=c := by
        by_contra hn
        exact Finset.disjoint_left.mp (p.apart _ hp.choose.property _ c.property (fun e=>hn (Subtype.ext e))) hp.choose_spec hx
      simp only [g,dif_pos hp,he]
    obtain ⟨j,hj,hv⟩ := hu g (fun x hx=>(gd x (Finset.mem_union_left _ hx)).trans (ab x hx))
    obtain ⟨C,hC,hcover⟩ := covers j; let c : p.parts := ⟨C,hC⟩
    have inc : vars φ j ⊆ E∪C := by
      intro x hx; rcases Finset.mem_union.mp (relevant j hj hx) with hd|ha
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hd)
      · by_cases hb : x∈B
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨ha,hb⟩))
        · exact Finset.mem_union_right _ (hcover (mem_area.mpr ⟨ha,hx,hb⟩))
    apply False.elim; apply good c j (Finset.mem_filter.mpr ⟨hj,inc⟩)
    intro l hl; have hx := inc (literal_var hl)
    have he : f c l.1 = g l.1 := by
      rcases Finset.mem_union.mp hx with hd|hc
      · exact (agree c _ hd).trans (gd _ hd).symm
      · exact (gc c hc).symm
    exact he.trans (hv l hl)

end BoundedPrimalTreewidthLogDegreeIPS.Sep

-- Source module: PrimalSearch
noncomputable section
open Classical
namespace BoundedPrimalTreewidthLogDegreeIPS.Sep
variable {n : ℕ}

inductive Search (φ : CNF n) : SetV n → Bits n → ℕ → Prop where
  | stop {d a h} (j : Fin φ.length) : vars φ j ⊆ d → Violated φ j a → Search φ d a h
  | ask {d a h} (i : Fin n) : i∉d → Search φ (insert i d) (Function.update a i false) h →
      Search φ (insert i d) (Function.update a i true) h → Search φ d a (h+1)

theorem Search.grow {φ : CNF n} {d a h H} (q : Search φ d a h) (hi : h ≤ H) : Search φ d a H := by
  induction q generalizing H with
  | stop j hr hv => exact .stop j hr hv
  | ask i hn _ _ il ir => cases H with
                           | zero => omega
                           | succ k => exact .ask i hn (il (by omega)) (ir (by omega))

theorem ask_batch {φ : CNF n} (S d : SetV n) (a : Bits n) (h : ℕ) (dis : Disjoint S d)
    (finish : ∀b,Agree d a b→Search φ (d∪S) b h) : Search φ d a (h+S.card) := by
  induction S using Finset.induction_on generalizing d a with
  | empty => simpa using finish a (fun _ _=>rfl)
  | @insert i S hn ih =>
    obtain ⟨hi,hd⟩ := Finset.disjoint_insert_left.mp dis
    rw [Finset.card_insert_of_notMem hn,←Nat.add_assoc]
    apply Search.ask i hi
    all_goals
      apply ih (insert i d) _ (Finset.disjoint_insert_right.mpr ⟨hn,hd⟩)
      intro b hb; rw [Finset.insert_union,←Finset.union_insert]
      apply finish; intro x hx
      have ne : x ≠ i := fun e=>hi (e ▸ hx)
      rw [hb x (Finset.mem_insert_of_mem hx),Function.update_of_ne ne]

theorem scoped_search {w : ℕ} {φ : CNF n} {tree : Tree n} (dec : IsPrimalTreeDecomposition φ w tree)
    (t : ℕ) : ∀ (A d : SetV n) (J : Indices φ) (a : Bits n), A.card < 2^t → Disjoint A d →
      Unsat φ J d a → (∀ j∈J,vars φ j ⊆ d∪A) → Search φ d a ((w+1)*t) := by
  induction t with
  | zero =>
    intro A d J a hA _ h rh
    have ea : A=∅ := Finset.card_eq_zero.mp (by simpa using hA)
    obtain ⟨j,hj,hv⟩ := h a (fun _ _=>rfl)
    exact .stop j (by simpa [ea] using rh j hj) hv
  | succ t ih =>
    intro A d J a hA dis h rh
    obtain ⟨B,hB,p,hc⟩ := separator dec A
    let S := A∩B
    have hs : S.card ≤ w+1 := (Finset.card_le_card Finset.inter_subset_right).trans hB
    apply Search.grow (H:=(w+1)*(t+1)) (h:=(w+1)*t+S.card) _ (by rw [Nat.mul_succ]; omega)
    apply ask_batch S d a _ (dis.mono_left Finset.inter_subset_left)
    intro b ab
    obtain ⟨C,hC,I,rel,hu⟩ := bad_subsystem p hc h rh ab
    have hsize := p.bound C hC
    have sm : C.card < 2^t := by rw [pow_succ] at hA; omega
    have ds : Disjoint C (d∪S) := by
      apply Finset.disjoint_left.mpr; intro x hx he
      obtain ⟨ha,hnb⟩ := Finset.mem_sdiff.mp (p.inside C hC hx)
      rcases Finset.mem_union.mp he with hd|hs
      · exact Finset.disjoint_left.mp dis ha hd
      · exact hnb (Finset.mem_inter.mp hs).2
    exact ih C (d∪S) I b sm ds hu rel

theorem complete_search {w : ℕ} {φ : CNF n} {tree : Tree n} (dec : IsPrimalTreeDecomposition φ w tree)
    (h : CNFUnsatisfiable φ) : Search φ ∅ (fun _=>false) (logarithmicScale n w) := by
  apply scoped_search dec (Nat.log2 (n+1)+1) Finset.univ ∅ Finset.univ
  · simpa using (Nat.lt_succ_self n).trans (Nat.lt_log2_self (n:=n+1))
  · simp
  · intro a _; obtain ⟨j,hj⟩ := h a; exact ⟨j,Finset.mem_univ _,eval_violated hj⟩
  · simp

end BoundedPrimalTreewidthLogDegreeIPS.Sep

-- Source module: PrimalIndicators
noncomputable section
open Classical MvPolynomial
namespace BoundedPrimalTreewidthLogDegreeIPS.Sep
variable {n m : ℕ}

def bit (a : Bits n) (i : Fin n) : Poly (Fin n) := if a i then X i else 1+X i
def indicator (s : SetV n) (a : Bits n) := ∏ i∈s,bit a i

theorem indicator_degree (s : SetV n) (a : Bits n) : (indicator s a).totalDegree ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [indicator]
  | @insert i s hn ih =>
    have hb : (bit a i).totalDegree ≤ 1 := by
      unfold bit; split
      · simp
      · exact (totalDegree_add _ _).trans (by simp)
    rw [Finset.card_insert_of_notMem hn]; unfold indicator; rw [Finset.prod_insert hn]
    apply (totalDegree_mul _ _).trans; change _ + (indicator s a).totalDegree ≤ _; omega

theorem clause_eq_indicator {φ : CNF n} {j : Fin φ.length} {a : Bits n} (v : Violated φ j a) : cnfFalsity φ j=indicator (vars φ j) a := by
  have inj : Set.InjOn Prod.fst (↑(φ.get j) : Set (Literal n)) := by
    intro l hl r hr eq; apply Prod.ext eq
    have e : (!l.2) = (!r.2) := (v l hl).symm.trans ((congrArg a eq).trans (v r hr))
    simpa using congrArg Bool.not e
  unfold cnfFalsity clauseFalsity indicator vars clauseVariables; rw [Finset.prod_image inj]
  apply Finset.prod_congr rfl; intro l hl; have hv := v l hl
  obtain ⟨x,b⟩ := l; cases b <;> simp_all [literalFalsity,bit]

theorem children_indicators (d : SetV n) (a : Bits n) (i : Fin n) (hn : i∉d) :
    indicator (insert i d) (Function.update a i false)+indicator (insert i d) (Function.update a i true)=indicator d a := by
  have tail (b : Bool) : indicator d (Function.update a i b)=indicator d a := by
    apply Finset.prod_congr rfl; intro j hj; have ne : j ≠ i := fun e=>hn (e ▸ hj)
    simp [bit,Function.update_of_ne ne]
  have hi (b : Bool) : indicator (insert i d) (Function.update a i b) = (if b then X i else 1+X i)*indicator d a := by
    change (∏ j∈insert i d, bit (Function.update a i b) j) = (if b then X i else 1+X i)*indicator d a
    rw [Finset.prod_insert hn]; change _ * indicator d _ = _; rw [tail]; simp [bit]
  rw [hi,hi]; simp only [Bool.false_eq_true,if_false,if_true,←add_mul,add_assoc,CharTwo.add_self_eq_zero,add_zero,one_mul]

theorem embed_make (s : SetV n) (a : Bits n) : ∃ e : Expr (IPSVariable n m),
    e.poly=embedOriginalVariables (indicator s a) ∧ e.size≤4*s.card+1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨.one,by simp [Expr.poly,indicator,embedOriginalVariables],by simp [Expr.size]⟩
  | @insert i s hn ih =>
    obtain ⟨e,he,hs⟩ := ih
    let w : Expr (IPSVariable n m) := if a i then .input (Sum.inl i) else .add .one (.input (Sum.inl i))
    have hw : w.poly=embedOriginalVariables (bit a i) := by cases eq : a i <;> simp [eq,w,bit,Expr.poly,embedOriginalVariables]
    have ws : w.size ≤ 3 := by cases eq : a i <;> simp [eq,w,Expr.size]
    refine ⟨.mul w e,?_,?_⟩
    · change w.poly*e.poly=_; rw [hw,he]; simp [indicator,Finset.prod_insert hn,embedOriginalVariables]
    · change w.size+e.size+1 ≤ _; rw [Finset.card_insert_of_notMem hn]; omega

def lifted {m : ℕ} (p : IPSPolynomial n m) := ∃ f : Fin m→Poly (Fin n), p=∑j,embedOriginalVariables (f j)*clausePlaceholder j

theorem lifted_add {p q : IPSPolynomial n m} (hp : lifted p) (hq : lifted q) : lifted (p+q) := by
  obtain ⟨f,rfl⟩ := hp; obtain ⟨g,rfl⟩ := hq
  exact ⟨fun j=>f j+g j,by simp [embedOriginalVariables,add_mul,Finset.sum_add_distrib]⟩

theorem lifted_one (f : Poly (Fin n)) (j : Fin m) : lifted (embedOriginalVariables f * clausePlaceholder j) := by
  refine ⟨fun k=> if j=k then f else 0,?_⟩
  classical
  rw [Finset.sum_eq_single j]; · simp
  · intro k _ hk; simp [Ne.symm hk,embedOriginalVariables]
  · simp

theorem lifted_original {p : IPSPolynomial n m} (hp : lifted p) : ∃ f g,p=placeholderLinearForm f g := by
  obtain ⟨f,h⟩ := hp; exact ⟨f,fun _ => 0,by simpa [placeholderLinearForm,embedOriginalVariables] using h⟩

theorem gen_embed (φ : CNF n) (f : Poly (Fin n)) : (aeval (generatorSubstitution φ)) (embedOriginalVariables f) = f := by
  unfold embedOriginalVariables; rw [aeval_rename]; change aeval X f = f; rw [aeval_X_left]; rfl

end BoundedPrimalTreewidthLogDegreeIPS.Sep

-- Source module: PrimalComplete
noncomputable section
open Classical MvPolynomial
namespace BoundedPrimalTreewidthLogDegreeIPS.Sep
variable {n : ℕ}

def Certified (φ : CNF n) (d : SetV n) (a : Bits n) (h : ℕ) :=
  ∃ e : Expr (IPSVariable n φ.length), lifted e.poly ∧
    (aeval (zeroPlaceholderSubstitution (n:=n) (m:=φ.length))) e.poly=0 ∧
    (aeval (generatorSubstitution φ)) e.poly=indicator d a ∧ e.poly.totalDegree ≤ d.card+h+1 ∧
    e.size+1 ≤ 2^h*(4*(d.card+h)+6)

theorem certified_search {φ : CNF n} {d a h} (q : Search φ d a h) : Certified φ d a h := by
  induction q with
  | @stop d a h j hj hv =>
    let s := d \ vars φ j
    obtain ⟨u,he,hu⟩ := embed_make (m:=φ.length) s a
    let e : Expr (IPSVariable n φ.length) := .mul u (.input (.inr (.inl j)))
    have ep : e.poly=embedOriginalVariables (indicator s a)*clausePlaceholder j := by simp only [e,Expr.poly,he,clausePlaceholder]
    have hs : s.card ≤ d.card := Finset.card_le_card Finset.sdiff_subset
    refine ⟨e,ep ▸ lifted_one _ _,?_,?_,?_,?_⟩
    · rw [ep,map_mul,clausePlaceholder,aeval_X]; simp [zeroPlaceholderSubstitution]
    · rw [ep,map_mul,gen_embed,clausePlaceholder,aeval_X]; change indicator s a * cnfFalsity φ j = _
      rw [clause_eq_indicator hv]; exact Finset.prod_sdiff hj
    · rw [ep]; apply (totalDegree_mul _ _).trans
      have hi : (embedOriginalVariables (m:=φ.length) (indicator s a)).totalDegree ≤ s.card :=
        (totalDegree_rename_le _ _).trans (indicator_degree s a)
      have hp : (clausePlaceholder (n:=n) j).totalDegree = 1 := totalDegree_X _
      omega
    · change u.size+1+1+1 ≤ _
      have hh : 1 ≤ 2^h := Nat.one_le_pow _ _ (by decide)
      exact (show u.size+1+1+1 ≤ 4*(d.card+h)+6 by omega).trans (Nat.le_mul_of_pos_left _ hh)
  | @ask d a h i hi _ _ ih₀ ih₁ =>
    obtain ⟨l,ll,lz,lg,ld,ls⟩ := ih₀; obtain ⟨r,rl,rz,rg,rd,rs⟩ := ih₁
    rw [Finset.card_insert_of_notMem hi] at ld ls rd rs
    let e : Expr (IPSVariable n φ.length) := .add l r
    refine ⟨e,lifted_add ll rl,?_,?_,?_,?_⟩
    · change aeval _ (l.poly+r.poly)=_; rw [map_add,lz,rz,zero_add]
    · change aeval _ (l.poly+r.poly)=_; rw [map_add,lg,rg,children_indicators _ _ _ hi]
    · exact (totalDegree_add _ _).trans (max_le (by omega) (by omega))
    · change l.size+r.size+1+1 ≤ _
      rw [pow_succ]; have eq : d.card+1+h=d.card+(h+1) := by omega
      rw [eq] at ls rs; rw [Nat.mul_right_comm (2^h) 2 _,Nat.mul_two]; omega

theorem full_treewidth : FullClaim := by
  refine ⟨11,?_⟩; intro n w φ _ uns htree; obtain ⟨t,dec⟩ := htree
  let L := logarithmicScale n w
  have hl : 0<L := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  obtain ⟨e,lin,hz,hg,degree,size⟩ := certified_search (complete_search dec uns)
  obtain ⟨c,o,ho,hval,hs⟩ := Expr.compile e
  change _ ≤ (∅ : SetV n).card+L+1 at degree
  change _ ≤ 2^L * (4*((∅ : SetV n).card+L)+6) at size
  simp only [Finset.card_empty,Nat.zero_add] at size degree
  refine ⟨c,o,⟨ho,by rw [hval]; exact hz,by rw [hval,hg]; simp [indicator]⟩,?_,?_,?_⟩
  · unfold PlaceholderLinear; rw [hval]; exact lifted_original lin
  · rw [hval]; change _ ≤ 11*L; omega
  · rw [hs]; change _ ≤ 2^(11*L)
    calc
      _ ≤ 2^L*(4*L+6) := (Nat.le_succ _).trans size
      _ ≤ 2^L*2^(4*L+6) := Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_two_pow_self (n:=4*L+6)))
      _ = 2^(L+(4*L+6)) := (pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end BoundedPrimalTreewidthLogDegreeIPS.Sep

theorem solution : BoundedPrimalTreewidthLogDegreeIPS.FullClaim := BoundedPrimalTreewidthLogDegreeIPS.Sep.full_treewidth

#print axioms solution
