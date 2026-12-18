-- Prove2me | solution 1 for OptCorrEqEFG.table_validity_test
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:48:27.717808+00:00
-- url     : https://prove2.me/submissions/13647bfc-1dba-4304-b845-d11ae591ad69

import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_b4.hex_6a.Def_OptCorrEqEFG_GameTables
set_option autoImplicit false
namespace OptCorrEqEFG.TablePaths
open GameTables
open Classical
abbrev Vertex (d : EFGData) := Fin d.nodes.length
abbrev RawRow := FlatKind × Option (ℕ × (ℚ ⊕ ℕ))
def row (d : EFGData) (v : ℕ) : RawRow := d.nodes.getD v (.chance,none)
def parent (d : EFGData) (v : ℕ) : ℕ :=
  match (row d v).2 with
  | none => d.nodes.length
  | some (p,_) => if p < d.nodes.length then p else d.nodes.length
/- Children in order along the path from the root. -/
def chain (d : EFGData) (n v : ℕ) :=
  (((List.range n).map fun j => (parent d)^[j] v).filter fun t => parent d t < d.nodes.length).reverse
def observe (d : EFGData) (i v : ℕ) : Option (ℕ × ℕ) :=
  match (row d (parent d v)).1,(row d v).2 with
  | .player p I,some (_,.inr a) => if p=i then some (I,a) else none
  | _,_ => none
def personal (d : EFGData) (i v : ℕ) := (chain d d.nodes.length v).filterMap (observe d i)
private theorem row_fin (d : EFGData) (v : Vertex d) : row d v.val = d.nodes.get v :=
  List.getD_eq_get _ _ _
private theorem row_end (d : EFGData) : row d d.nodes.length = (.chance,none) := by simp [row,List.getD_eq_getElem?_getD]
private theorem par_end (d : EFGData) : parent d d.nodes.length = d.nodes.length := by rw [parent,row_end]
private theorem chain_step (d : EFGData) (n v : ℕ) :
    chain d (n+1) v = chain d n (parent d v) ++ (if parent d v < d.nodes.length then [v] else []) := by
  unfold chain
  rw [List.range_succ_eq_map,List.map_cons,List.map_map,List.filter_cons]
  simp only [Function.comp_def,Function.iterate_succ_apply,Function.iterate_zero_apply]
  by_cases hv : parent d v < d.nodes.length <;> simp [hv]
private theorem chain_end (d : EFGData) (n : ℕ) : chain d n d.nodes.length = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chain_step,par_end,ih]

private theorem none_stop (d : EFGData) (v : Vertex d) (h : d.toEFG.inEdge v=none) :
    parent d v.val = d.nodes.length := by
  cases e : (d.nodes.get v).2 with
  | none => rw [parent,row_fin,e]
  | some z =>
    obtain ⟨p,l⟩ := z
    rw [parent,row_fin,e]
    by_cases hp : p < d.nodes.length
    · have hh : d.toEFG.inEdge v = some (⟨p,hp⟩,l) := by
        change (match (d.nodes.get v).2 with | none => none | some (p,l) => if h : p<d.nodes.length then some ((⟨p,h⟩ : Vertex d),l) else none) = _
        simp only [e,dif_pos hp]
      rw [h] at hh;cases hh
    · simp [hp]

private theorem some_raw (d : EFGData) {v p : Vertex d} {l} (h : d.toEFG.inEdge v = some (p,l)) :
    (row d v.val).2 = some (p.val,l) ∧ parent d v.val=p.val := by
  cases e : (d.nodes.get v).2 with
  | none =>
    have hh : d.toEFG.inEdge v=none := by
      change (match (d.nodes.get v).2 with | none => none | some (p,l) => if h : p<d.nodes.length then some ((⟨p,h⟩ : Vertex d),l) else none) = _
      simp only [e]
    rw [hh] at h;cases h
  | some z =>
    obtain ⟨j,a⟩ := z
    change (match (d.nodes.get v).2 with | none => none | some (p,l) => if h : p<d.nodes.length then some ((⟨p,h⟩ : Vertex d),l) else none) = some (p,l) at h
    simp only [e] at h
    split at h <;> rename_i hlt
    · cases h
      constructor
      · rw [row_fin,e]
      · rw [parent,row_fin,e]; exact if_pos hlt
    · contradiction

private noncomputable def histItem (d : EFGData) (i : Fin d.n) (e : Vertex d × (ℚ ⊕ ℕ)) : Option (ℕ × ℕ) :=
  match d.toEFG.kind e.1,e.2 with
  | .player j I,.inr a => if j=i then some (I,a) else none
  | _,_ => none

private theorem obs_eq (d : EFGData) (i : Fin d.n) {p v : Vertex d} {l}
    (h : d.toEFG.inEdge v=some (p,l)) : observe d i.val v.val = histItem d i (p,l) := by
  obtain ⟨he,hp⟩ := some_raw d h
  unfold observe histItem
  rw [hp,he,row_fin]
  unfold EFGData.toEFG
  cases k : (d.nodes.get p).1 <;> cases l <;> dsimp only <;> simp only [k] <;> try rfl
  case player.inr j I a =>
    by_cases hj : j<d.n
    · simp [hj,Fin.ext_iff]
    · have hn : j ≠ i.val := fun e => hj (e ▸ i.isLt)
      simp [hj,hn]
  case player.inl j I a => by_cases hj : j < d.n <;> simp only [hj, dif_pos, dif_neg] <;> rfl

theorem personal_eq (d : EFGData) (i : Fin d.n) (v : Vertex d) :
    personal d i.val v.val = d.toEFG.hist i v := by
  have h (n : ℕ) (v : Vertex d) : (chain d n v.val).filterMap (observe d i.val) =
      (d.toEFG.pathAux n v).filterMap (histItem d i) := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      rw [chain_step,EFG.pathAux]
      cases he : d.toEFG.inEdge v with
      | none => simp [none_stop d v he,chain_end]
      | some pair =>
        obtain ⟨p,l⟩ := pair
        simp only [(some_raw d he).2,if_pos p.isLt,List.filterMap_append,ih p,List.filterMap_cons,
          List.filterMap_nil,obs_eq d i he]
  unfold personal EFG.hist EFG.path
  rw [Fintype.card_fin]
  convert h d.nodes.length v using 2
  rename_i x hx
  rcases x with ⟨u,l⟩
  unfold histItem
  cases hu : d.toEFG.kind u <;> cases l <;> simp [hu] <;> split <;> simp_all
end OptCorrEqEFG.TablePaths
namespace OptCorrEqEFG.WalkTables
open GameTables Turing.MultiTapeTM ComputableTidilyInPolyTime
abbrev Hist := List (ℕ × ℕ)
abbrev encHist := encList (encPair encUnary encUnary)
def size (d : Data) := d.2.2.1.length
def record (d : Data) (v : ℕ) := d.2.2.1.getD v ((1,[],0,0),(0,0,0,0))
def par (d : Data) (v : ℕ) := let e := (record d v).2
  if e.1=0 then size d else if e.2.1 < size d then e.2.1 else size d
def parents (d : Data) (v : ℕ) :=
  (((List.range (size d)).map fun j => (par d)^[j] v).filter fun t => par d t < size d).reverse
def keep (d : Data) (i v : ℕ) :=
  let e := (record d v).2
  let k := (record d (par d v)).1
  decide (1 < k.1) && decide (1 < e.1) && decide (k.2.2.1=i)
def item (d : Data) (v : ℕ) :=
  ((record d (par d v)).1.2.2.2,(record d v).2.2.2.2)
def hist (d : Data) (i v : ℕ) := ((parents d v).filter (keep d i)).map (item d)

variable {γ : Type} {input : γ ↪ List Bool}
@[local fun_prop] theorem pSize {d : γ → Data} (hd : ComputableTidilyInPolyTime d input encData) :
    ComputableTidilyInPolyTime (fun x => size (d x)) input encUnary := by unfold size;fun_prop
private theorem lookupT {α : Type} {e : α ↪ List Bool} {l : γ → List α} {v : γ → ℕ}
    (z : α) (hl : ComputableTidilyInPolyTime l input (encList e)) (hv : ComputableTidilyInPolyTime v input encUnary) :
    ComputableTidilyInPolyTime (fun x => (l x).getD (v x) z) input e :=
  (listGetD (encA:=e) (encL:=encList e) z).comp (hl.prod hv)
@[local fun_prop] theorem pRecord {d : γ → Data} {v : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hv : ComputableTidilyInPolyTime v input encUnary) :
    ComputableTidilyInPolyTime (fun x => record (d x) (v x)) input encRow := by
  unfold record
  have hl : ComputableTidilyInPolyTime (fun x => (d x).2.2.1) input (encList encRow) := by fun_prop
  exact lookupT _ hl hv
@[local fun_prop] theorem pPar {d : γ → Data} {v : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hv : ComputableTidilyInPolyTime v input encUnary) :
    ComputableTidilyInPolyTime (fun x => par (d x) (v x)) input encUnary := by
  unfold par; dsimp only
  have he := pRecord hd hv
  have ht : ComputableTidilyInPolyTime (fun x => (record (d x) (v x)).2.1) input encUnary := by fun_prop
  have hp : ComputableTidilyInPolyTime (fun x => (record (d x) (v x)).2.2.1) input encUnary := by fun_prop
  exact ite_decide (decide_eq' ht (const 0)) (pSize hd) (ite_decide (unary_lt' hp (pSize hd)) hp (pSize hd))
private theorem par_le (d : Data) (v : ℕ) : par d v ≤ size d := by unfold par;dsimp only;split <;> (first | rfl | split <;> omega)
private theorem pIter {d : γ → Data} {v j : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hv : ComputableTidilyInPolyTime v input encUnary) (hj : ComputableTidilyInPolyTime j input encUnary) :
    ComputableTidilyInPolyTime (fun x => (par (d x))^[j x] (v x)) input encUnary := by
  apply iterateWithInput_of_bounded_growth hj hv (pPar (hd.comp (fst _ _)) (snd _ _))
  refine ⟨polyBounded (pSize hd),?_⟩
  intro x s
  simpa only [encUnary_apply,List.length_replicate] using
    (par_le (d x) s).trans (Nat.le_add_left _ s)
@[local fun_prop] theorem pParents {d : γ → Data} {v : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hv : ComputableTidilyInPolyTime v input encUnary) :
    ComputableTidilyInPolyTime (fun x => parents (d x) (v x)) input (encList encUnary) := by
  unfold parents
  apply listReverseWithInput
  apply filterWithInput
  · apply mapWithInput (encA:=encUnary)
    · fun_prop
    · exact pIter (hd.comp (fst _ _)) (hv.comp (fst _ _)) (snd _ _)
  · apply unary_lt' (pPar (hd.comp (fst _ _)) (snd _ _)) (pSize (hd.comp (fst _ _)))
@[local fun_prop] theorem pKeep {d : γ → Data} {i v : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hi : ComputableTidilyInPolyTime i input encUnary) (hv : ComputableTidilyInPolyTime v input encUnary) :
    ComputableTidilyInPolyTime (fun x => keep (d x) (i x) (v x)) input encBool := by
  unfold keep;dsimp only
  apply bool_and'
  · apply bool_and' <;> apply unary_lt' <;> fun_prop
  · apply decide_eq' (encB:=encUnary) <;> fun_prop
@[local fun_prop] theorem pItem {d : γ → Data} {v : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hv : ComputableTidilyInPolyTime v input encUnary) :
    ComputableTidilyInPolyTime (fun x => item (d x) (v x)) input (encPair encUnary encUnary) := by unfold item;apply prod <;> fun_prop
@[local fun_prop] theorem pHist {d : γ → Data} {i v : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hi : ComputableTidilyInPolyTime i input encUnary) (hv : ComputableTidilyInPolyTime v input encUnary) :
    ComputableTidilyInPolyTime (fun x => hist (d x) (i x) (v x)) input encHist := by
  unfold hist;apply mapWithInput (encA:=encUnary)
  · apply filterWithInput (pParents hd hv)
    exact pKeep (hd.comp (fst _ _)) (hi.comp (fst _ _)) (snd _ _)
  · exact pItem (hd.comp (fst _ _)) (snd _ _)
end OptCorrEqEFG.WalkTables
namespace OptCorrEqEFG.WalkTables
open GameTables
private theorem size_eq (d : Data) : (asThreshold d).game.nodes.length = size d := by simp [asThreshold,size]
private theorem row_eq (d : Data) (v : ℕ) :
    TablePaths.row (asThreshold d).game v = (flatKind (record d v).1,flatEdge (record d v).2) := by
  unfold TablePaths.row record
  change (d.2.2.1.map (fun r => (flatKind r.1,flatEdge r.2))).getD v
      ((fun r : Row => (flatKind r.1,flatEdge r.2)) ((1,[],0,0),(0,0,0,0))) = _
  rw [List.getD_map]
private theorem par_eq (d : Data) (v : ℕ) : TablePaths.parent (asThreshold d).game v = par d v := by
  simp only [TablePaths.parent,row_eq,flatEdge,par,size_eq]
  by_cases h : (record d v).2.1 = 0 <;> simp [h]
private theorem parents_eq (d : Data) (v : ℕ) : TablePaths.chain (asThreshold d).game (size d) v = parents d v := by
  simp only [TablePaths.chain,parents,funext (par_eq d),size_eq]
private theorem observe_eq (d : Data) (i v : ℕ) : TablePaths.observe (asThreshold d).game i v =
    if keep d i v then some (item d v) else none := by
  simp only [TablePaths.observe,par_eq,row_eq,flatKind,flatEdge,keep,item]
  by_cases hk0 : (record d (par d v)).1.1 = 0
  · simp [hk0]
  by_cases hk1 : (record d (par d v)).1.1 = 1
  · simp [hk1]
  have hk : 1 < (record d (par d v)).1.1 := by omega
  by_cases he0 : (record d v).2.1 = 0
  · simp [he0,hk0,hk1]
  by_cases he1 : (record d v).2.1 = 1
  · simp [he1,hk0,hk1]
  have he : 1 < (record d v).2.1 := by omega
  simp [hk0,hk1,he0,he1,hk,he]
theorem hist_eq (d : Data) (i : Fin d.1) (v : Fin (asThreshold d).game.nodes.length) :
    hist d i.val v.val = (asThreshold d).game.toEFG.hist i v := by
  rw [← TablePaths.personal_eq (asThreshold d).game i v]
  unfold TablePaths.personal hist
  have hc (a : ℕ) : TablePaths.chain (asThreshold d).game (asThreshold d).game.nodes.length a = parents d a := by rw [size_eq,parents_eq]
  rw [hc]
  generalize parents d v.val = vs
  induction vs with
  | nil => rfl
  | cons a l ih => by_cases ha : keep d i.val a <;> simp [List.filter_cons,observe_eq,ha,ih]
end OptCorrEqEFG.WalkTables
namespace OptCorrEqEFG.TapeTest
open GameTables WalkTables
/-- Indices are unary in all of these finite traversals. -/
def every (b : ℕ) (f : ℕ → Bool) := (List.range b).all f
def existsB (b : ℕ) (f : ℕ → Bool) := (List.range b).any f
def exactlyOne (b : ℕ) (f : ℕ → Bool) := decide (((List.range b).filter f).length = 1)
def nI (d : Data) (i : ℕ) := (d.2.1.getD i []).length
def nA (d : Data) (i I : ℕ) := (d.2.1.getD i []).getD I 0
def rootB (d : Data) (v : ℕ) := decide ((record d v).2.1 = 0)
def childB (d : Data) (u v : ℕ) := decide (par d v = u)
def playerB (d : Data) (i I v : ℕ) :=
  let k := (record d v).1
  decide (1 < k.1) && decide (k.2.2.1=i) && decide (k.2.2.2=I)
def actionB (d : Data) (u a v : ℕ) :=
  let e := (record d v).2
  childB d u v && decide (1<e.1) && decide (e.2.2.2=a)
def shapeB (d : Data) (v : ℕ) :=
  let k := (record d v).1
  let e := (record d v).2
  (if k.1=0 then decide (k.2.1.length=d.1) else decide (k.1=1) || decide (k.2.2.1<d.1)) &&
    (decide (e.1=0) || decide (e.2.1<v))
def chanceRow (d : Data) (u : ℕ) :=
  every (size d) (fun v => !(childB d u v) || (decide ((record d v).2.1=1) && decide (0≤(record d v).2.2.2.1))) &&
  decide (((List.range (size d)).map (fun v => if childB d u v then (record d v).2.2.2.1 else 0)).sum=1)
def playerRow (d : Data) (u i I : ℕ) :=
  decide (I<nI d i) && decide (0<nA d i I) &&
  every (size d) (fun v => !(childB d u v) || (decide (1<(record d v).2.1) && decide ((record d v).2.2.2.2<nA d i I))) &&
  every (nA d i I) (fun a => exactlyOne (size d) (actionB d u a))
def outgoing (d : Data) (u : ℕ) :=
  let k := (record d u).1
  if k.1=0 then every (size d) (fun v => !(childB d u v))
  else if k.1=1 then chanceRow d u else playerRow d u k.2.2.1 k.2.2.2
def infoB (d : Data) (i I : ℕ) :=
  existsB (size d) (playerB d i I) &&
  every (size d) (fun u => !playerB d i I u || every (size d) (fun v =>
    !playerB d i I v || decide (hist d i u = hist d i v)))
def ok (d : Data) := decide (d.2.1.length=d.1) && decide (d.2.2.2.1.length=d.1) &&
  every (size d) (shapeB d) && exactlyOne (size d) (rootB d) && every (size d) (outgoing d) &&
  every d.1 (fun i => every (nI d i) (infoB d i))
end OptCorrEqEFG.TapeTest
namespace OptCorrEqEFG.TapeTest
open GameTables WalkTables
open Classical
private theorem every_iff (b : ℕ) (f : ℕ → Bool) : every b f = true ↔ ∀ v : Fin b, f v := by
  simp only [every,List.all_eq_true,List.mem_range]
  exact ⟨fun h v => h _ v.isLt,fun h v hv => h ⟨v,hv⟩⟩
private theorem exists_iff (b : ℕ) (f : ℕ → Bool) : existsB b f = true ↔ ∃ v : Fin b, f v := by
  simp only [existsB,List.any_eq_true,List.mem_range]
  exact ⟨fun ⟨v,hv,h⟩ => ⟨⟨v,hv⟩,h⟩,fun ⟨v,h⟩ => ⟨v,v.isLt,h⟩⟩
private theorem one_iff (b : ℕ) (f : ℕ → Bool) : exactlyOne b f = true ↔ ∃! v : Fin b, f v := by
  let vs := (List.range b).filter f
  have hm (v) : v ∈ vs.toFinset ↔ v < b ∧ f v = true := by simp [vs]
  change decide (vs.length=1) = true ↔ _
  rw [decide_eq_true_eq,← List.toFinset_card_of_nodup (List.nodup_range.filter _ : vs.Nodup), Finset.card_eq_one]
  constructor
  · rintro ⟨v,hv⟩
    have h := (hm v).mp (by rw [hv];simp)
    refine ⟨⟨v,h.1⟩,h.2,?_⟩
    intro w hw
    have hmem := (hm w.val).mpr ⟨w.isLt,hw⟩
    rw [hv,Finset.mem_singleton] at hmem
    exact Fin.ext hmem
  · rintro ⟨v,hv,hu⟩
    refine ⟨v.val,Finset.ext fun w => ?_⟩
    rw [hm,Finset.mem_singleton]
    exact ⟨fun h => congrArg Fin.val (hu ⟨w,h.1⟩ h.2),fun e => e ▸ ⟨v.isLt,hv⟩⟩

abbrev g (d : Data) := (asThreshold d).game
abbrev V (d : Data) := Fin (g d).nodes.length
private theorem index_lt (d : Data) (v : V d) : v.val < size d := by simpa only [WalkTables.size_eq] using v.isLt
private theorem row_fin (d : Data) (v : V d) :
    (g d).nodes.get v = (flatKind (record d v).1,flatEdge (record d v).2) :=
  (TablePaths.row_fin _ _).symm.trans (WalkTables.row_eq d _)
private theorem edge_def (d : Data) (v : V d) :
    (g d).toEFG.inEdge v = (flatEdge (record d v).2).bind (fun e =>
      if h : e.1 < (g d).nodes.length then some ((⟨e.1,h⟩ : V d),e.2) else none) := by
  change (match ((g d).nodes.get v).2 with
    | none => none
    | some (p,l) => if h : p < (g d).nodes.length then some ((⟨p,h⟩ : V d),l) else none) = _
  rw [row_fin]; dsimp only; cases flatEdge (record d v).2 <;> rfl
private theorem kind_def (d : Data) (v : V d) :
    (g d).toEFG.kind v = match flatKind (record d v).1 with
      | .leaf u => .leaf (fun i => u.getD i.val 0)
      | .chance => .chance
      | .player i I => if h : i<d.1 then .player ⟨i,h⟩ I else .chance := by
  change (match ((g d).nodes.get v).1 with
    | .leaf u => NodeKind.leaf (fun i => u.getD i.val 0)
    | .chance => NodeKind.chance
    | .player i I => if h : i<d.1 then .player ⟨i,h⟩ I else .chance) = _
  rw [row_fin]
  dsimp only
  cases flatKind (record d v).1 <;> rfl

private def Shape (d : Data) : Prop := ∀ v : V d, shapeB d v = true
private theorem shape_iff (d : Data) : Shape d ↔
    (∀ e ∈ (g d).nodes, match e.1 with
    | FlatKind.leaf u => u.length = (g d).n | .chance => True | .player i _ => i < (g d).n) ∧
    (∀ (v : V d) (p : ℕ) (l : ℚ ⊕ ℕ), ((g d).nodes.get v).2 = some (p,l) → p < v.val) := by
  have hk (v : V d) : (match ((g d).nodes.get v).1 with
      | FlatKind.leaf u => u.length = d.1 | .chance => True | .player i _ => i < d.1) ↔
      (if (record d v).1.1=0 then decide ((record d v).1.2.1.length=d.1)
      else decide ((record d v).1.1=1) || decide ((record d v).1.2.2.1<d.1))=true := by
    rw [row_fin]
    unfold flatKind
    by_cases h0 : (record d v).1.1=0 <;> by_cases h1 : (record d v).1.1=1 <;> simp [h0,h1]
  have he (v : V d) : (∀ p l, ((g d).nodes.get v).2=some (p,l) → p<v.val) ↔
      (decide ((record d v).2.1=0) || decide ((record d v).2.2.1<v.val))=true := by
    rw [row_fin]
    unfold flatEdge
    by_cases h0 : (record d v).2.1=0 <;> simp [h0]
  constructor
  · intro h;constructor
    · intro e he'
      obtain ⟨v,rfl⟩ := List.mem_iff_get.mp he'
      exact (hk v).mpr (Bool.and_eq_true_iff.mp (h v)).1
    · intro v
      exact (he v).mpr (Bool.and_eq_true_iff.mp (h v)).2
  · rintro ⟨h1,h2⟩ v
    exact Bool.and_eq_true_iff.mpr ⟨(hk v).mp (h1 _ (List.get_mem ..)),(he v).mp (h2 v)⟩
end OptCorrEqEFG.TapeTest
namespace OptCorrEqEFG.TapeTest
open GameTables WalkTables Classical
private def label (d : Data) (v : ℕ) : ℚ ⊕ ℕ :=
  let e := (record d v).2
  if e.1=1 then .inl e.2.2.1 else .inr e.2.2.2
private theorem rank_raw {d : Data} (s : Shape d) (v : V d) (hn : (record d v).2.1 ≠ 0) :
    (record d v).2.2.1 < v.val := by
  have h := (Bool.and_eq_true_iff.mp (s v)).2
  simpa [hn] using h
private theorem node_id {d : Data} (s : Shape d) (v : V d) (hk : 1 < (record d v).1.1) :
    (record d v).1.2.2.1 < d.1 := by
  have h := (Bool.and_eq_true_iff.mp (s v)).1
  have h0 : (record d v).1.1 ≠ 0 := by omega
  have h1 : (record d v).1.1 ≠ 1 := by omega
  simpa [h0,h1] using h
private theorem edge_root {d : Data} (s : Shape d) (v : V d) :
    (g d).toEFG.inEdge v = none ↔ rootB d v = true := by
  rw [edge_def]
  unfold flatEdge rootB
  by_cases hn : (record d v).2.1=0
  · simp [hn]
  · have h := (rank_raw s v hn).trans v.isLt
    simp [hn,h]
private theorem edge_link {d : Data} (s : Shape d) (u v : V d) (l : ℚ ⊕ ℕ) :
    (g d).toEFG.inEdge v = some (u,l) ↔ childB d u v = true ∧ label d v = l := by
  rw [edge_def]; unfold flatEdge childB par label;dsimp only
  by_cases hn : (record d v).2.1=0
  · have hu : size d ≠ u.val := (index_lt d u).ne'
    simp [hn,hu]
  · have h := (rank_raw s v hn).trans v.isLt
    have h' := (rank_raw s v hn).trans (index_lt d v)
    simp [hn,h,h',Fin.ext_iff]
private theorem edge_exists {d : Data} (s : Shape d) (u v : V d) :
    (∃ l, (g d).toEFG.inEdge v = some (u,l)) ↔ childB d u v = true := by
  simp only [edge_link s u v]; exact ⟨fun ⟨_,h,_⟩ => h, fun h => ⟨_,h,rfl⟩⟩
private theorem linked_rank {d : Data} (s : Shape d) (u v : V d) {l} (h : (g d).toEFG.inEdge v=some (u,l)) :
    u.val < v.val := by
  have h' := (edge_link s u v l).mp h
  by_cases hn : (record d v).2.1=0
  · have hh := (edge_root s v).mpr (by simp [rootB,hn])
    rw [hh] at h;contradiction
  · have hr := rank_raw s v hn
    have hp := h'.1
    simp only [childB,par,hn,if_false,if_pos (hr.trans (index_lt d v)),decide_eq_true_eq] at hp
    exact hp ▸ hr
private theorem is_leaf {d : Data} (s : Shape d) (v : V d) :
    (g d).toEFG.IsLeaf v ↔ (record d v).1.1=0 := by
  unfold EFG.IsLeaf;rw [kind_def];unfold flatKind
  by_cases hz : (record d v).1.1=0
  · simp [hz]
  by_cases ho : (record d v).1.1=1
  · simp [hz,ho]
  · have hp := node_id s v (by omega)
    simp [hz,ho,hp]
private theorem is_chance {d : Data} (s : Shape d) (v : V d) :
    (g d).toEFG.IsChance v ↔ (record d v).1.1=1 := by
  unfold EFG.IsChance;rw [kind_def];unfold flatKind
  by_cases hz : (record d v).1.1=0
  · simp [hz]
  by_cases ho : (record d v).1.1=1
  · simp [hz,ho]
  · have hp := node_id s v (by omega)
    simp [hz,ho,hp]
private theorem in_info {d : Data} (s : Shape d) (i : Fin d.1) (I : ℕ) (v : V d) :
    (g d).toEFG.InInfo i I v ↔ playerB d i I v = true := by
  unfold EFG.InInfo;rw [kind_def];unfold flatKind playerB
  by_cases hz : (record d v).1.1=0
  · simp [hz]
  by_cases ho : (record d v).1.1=1
  · simp [hz,ho]
  · have hk : 1 < (record d v).1.1 := by omega
    have hp := node_id s v hk
    simp only [hz,ho,if_false,dif_pos hp,hk,decide_true,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · intro h;cases h;exact ⟨rfl,rfl⟩
    · rintro ⟨hi,rfl⟩;congr 1;exact Fin.ext hi
private theorem action_link {d : Data} (s : Shape d) (u v : V d) (a : ℕ) :
    (g d).toEFG.inEdge v = some (u,.inr a) ↔ actionB d u a v = true := by
  rw [edge_link s u v];unfold label actionB; dsimp only
  by_cases hn : (record d v).2.1=0
  · have hu : size d ≠ u.val := (index_lt d u).ne'
    simp [childB,par,hn,hu]
  by_cases ho : (record d v).2.1=1
  · simp [ho]
  · have he : 1 < (record d v).2.1 := by omega
    simp [ho,he]

end OptCorrEqEFG.TapeTest
namespace OptCorrEqEFG.TapeTest
open GameTables WalkTables Classical
private theorem allV (d : Data) (f : ℕ → Bool) : every (size d) f = true ↔ ∀ v : V d, f v := by
  unfold V g; rw [WalkTables.size_eq,every_iff]
private theorem anyV (d : Data) (f : ℕ → Bool) : existsB (size d) f = true ↔ ∃ v : V d, f v := by
  unfold V g; rw [WalkTables.size_eq,exists_iff]
private theorem oneV (d : Data) (f : ℕ → Bool) : exactlyOne (size d) f = true ↔ ∃! v : V d, f v := by
  unfold V g; rw [WalkTables.size_eq,one_iff]
private theorem rat_sum_fin (n : ℕ) (f : ℕ → ℚ) : (((List.range n).map f).sum : ℝ) = ∑ j : Fin n, (f j : ℝ) := by
  have h : (List.range n).map f = List.ofFn (fun j : Fin n => f j) := by
    rw [List.ofFn_eq_map,← List.map_coe_finRange_eq_range,List.map_map];rfl
  rw [h,List.sum_ofFn];push_cast;rfl
private def prob (d : Data) (u v : ℕ) : ℚ := if childB d u v then (record d v).2.2.2.1 else 0
private def CS (d : Data) (u : V d) : Prop :=
    (∀ (v : V d) l, (g d).toEFG.inEdge v = some (u,l) → ∃ q : ℚ, l=Sum.inl q ∧ 0≤q) ∧
    ∑ v ∈ Finset.univ.filter (fun v => ∃ l, (g d).toEFG.inEdge v = some (u,l)), (g d).toEFG.edgeProb v = 1
private theorem chance_iff {d : Data} (s : Shape d) (u : V d) : chanceRow d u = true ↔ CS d u := by
  let labelOK := ∀ v : V d, childB d u v=true → (record d v).2.1=1 ∧ 0≤(record d v).2.2.2.1
  have he : labelOK ↔ ∀ (v : V d) l, (g d).toEFG.inEdge v=some (u,l) → ∃ q : ℚ, l=Sum.inl q ∧ 0≤q := by
    constructor
    · intro h v l hh
      obtain ⟨hc,hl⟩ := (edge_link s u v l).mp hh
      obtain ⟨ht,hp⟩ := h v hc
      exact ⟨_,hl.symm.trans (by simp [label,ht]),hp⟩
    · intro h v hc
      obtain ⟨q,hq,hp⟩ := h v (label d v) ((edge_link s u v _).mpr ⟨hc,rfl⟩)
      by_cases ht : (record d v).2.1=1
      · simp [label,ht] at hq;exact ⟨ht,hq ▸ hp⟩
      · simp [label,ht] at hq
  have hs (h : labelOK) :
      (((List.range (size d)).map (prob d u)).sum : ℝ) =
      ∑ v ∈ Finset.univ.filter (fun v => ∃ l, (g d).toEFG.inEdge v=some (u,l)), (g d).toEFG.edgeProb v := by
    rw [← WalkTables.size_eq d,rat_sum_fin,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    rw [edge_exists s u v]
    by_cases hc : childB d u v=true
    · have hl := (edge_link s u v _).mpr ⟨hc,rfl⟩
      rw [if_pos hc];simp [prob,hc,EFG.edgeProb,hl,label,(h v hc).1]
    · simp [prob,hc]
  change (_ && decide (((List.range (size d)).map (prob d u)).sum = 1))=true ↔ _
  rw [Bool.and_eq_true_iff,allV,decide_eq_true_eq]
  have hh (v : V d) :
      (!childB d u v || (decide ((record d v).2.1=1) && decide (0≤(record d v).2.2.2.1)))=true ↔
      (childB d u v = true → (record d v).2.1=1 ∧ 0≤(record d v).2.2.2.1) := by cases childB d u v <;> simp
  simp only [hh]
  constructor
  · rintro ⟨h,hp⟩;refine ⟨he.mp h,?_⟩;rw [← hs h,hp];norm_num
  · rintro ⟨h,hp⟩;refine ⟨he.mpr h,?_⟩
    exact_mod_cast (hs (he.mpr h)).trans hp

private def PS (d : Data) (u : V d) (i : Fin d.1) (I : ℕ) : Prop :=
  I<nI d i ∧ 0<nA d i I ∧
    (∀ (v : V d) l, (g d).toEFG.inEdge v=some (u,l) → ∃ a, l=Sum.inr a ∧ a<nA d i I) ∧
    ∀ a, a<nA d i I → ∃! v : V d, (g d).toEFG.inEdge v=some (u,Sum.inr a)
private theorem player_iff {d : Data} (s : Shape d) (u : V d) (i : Fin d.1) (I : ℕ) :
    playerRow d u i I = true ↔ PS d u i I := by
  simp only [playerRow,Bool.and_eq_true_iff,decide_eq_true_eq,allV,oneV,PS]
  simp only [every_iff,oneV]
  have hh (v : V d) : (!childB d u v || (decide (1<(record d v).2.1) && decide ((record d v).2.2.2.2<nA d i I)))=true ↔
      (childB d u v=true → 1<(record d v).2.1 ∧ (record d v).2.2.2.2<nA d i I) := by cases childB d u v <;> simp
  simp only [hh,← action_link s]
  constructor
  · rintro ⟨⟨⟨hI,ha⟩,hc⟩,hn⟩
    refine ⟨hI,ha,?_,fun a h => hn ⟨a,h⟩⟩
    intro v l h
    obtain ⟨hp,hl⟩ := (edge_link s u v _).mp h
    obtain ⟨ht,hb⟩ := hc v hp
    refine ⟨_,hl.symm.trans ?_,hb⟩;simp [label,show (record d v).2.1 ≠ 1 by omega]
  · rintro ⟨hI,ha,hc,hn⟩
    refine ⟨⟨⟨hI,ha⟩,?_⟩,fun a => hn a a.isLt⟩
    intro v hp
    have he := (edge_link s u v _).mpr ⟨hp,rfl⟩
    obtain ⟨a,hl,hb⟩ := hc v _ he
    have hz : (record d v).2.1 ≠ 0 := by
      intro e
      have hh' := (edge_root s v).mpr (by simp [rootB,e])
      rw [hh'] at he;contradiction
    by_cases ho : (record d v).2.1=1
    · simp [label,ho] at hl
    · simp [label,ho] at hl;exact ⟨by omega,hl ▸ hb⟩
end OptCorrEqEFG.TapeTest
namespace OptCorrEqEFG.TapeTest
open GameTables WalkTables Classical
private theorem wf_iff {d : Data} (s : Shape d) :
  (g d).toEFG.WellFormed ∧ (g d).toEFG.PerfectRecall ↔
    exactlyOne (size d) (rootB d)=true ∧ every (size d) (outgoing d)=true ∧
    every d.1 (fun i => every (nI d i) (infoB d i))=true := by
  rw [oneV,allV,every_iff];simp only [every_iff]
  have info (i : Fin d.1) (I : ℕ) : infoB d i I = true ↔
      (∃ u : V d, (g d).toEFG.InInfo i I u) ∧
      (∀ u v : V d, (g d).toEFG.InInfo i I u → (g d).toEFG.InInfo i I v →
        (g d).toEFG.hist i u = (g d).toEFG.hist i v) := by
    simp only [infoB,Bool.and_eq_true_iff,anyV,← in_info s,allV]
    constructor
    · rintro ⟨hex,h⟩; refine ⟨hex,?_⟩;intro u v hu hv
      have pu := (in_info s i I u).mp hu
      have pv := (in_info s i I v).mp hv
      have ha : every (size d) (fun v => !playerB d i I v || decide (hist d i u = hist d i v))=true := by simpa only [pu,Bool.not_true,Bool.false_or] using h u
      have hb := (allV _ _).mp ha v
      simpa only [pv,Bool.not_true,Bool.false_or,decide_eq_true_eq,hist_eq] using hb
    · rintro ⟨hex,h⟩; refine ⟨hex,?_⟩; intro u
      by_cases pu : playerB d i I u
      · simp only [pu,Bool.not_true,Bool.false_or,allV]
        intro v
        by_cases pv : playerB d i I v
        · simp [pv,hist_eq,h u v ((in_info s i I u).mpr pu) ((in_info s i I v).mpr pv)]
        · simp [pv]
      · simp [pu]
  have leaf (u : V d) (hz : (record d u).1.1=0) :
      outgoing d u = true ↔ ∀ (v : V d) l, (g d).toEFG.inEdge v ≠ some (u,l) := by
    simp only [outgoing,hz,if_true,allV,Bool.not_eq_true']
    constructor
    · intro h v l he
      have hh := (edge_link s u v l).mp he
      simp [h v] at hh
    · intro h v
      cases hc : childB d u v with
      | false => rfl
      | true => exact False.elim (h v _ ((edge_link s u v _).mpr ⟨hc,rfl⟩))
  have chance (u : V d) (ho : (record d u).1.1=1) : outgoing d u = true ↔ CS d u := by simp [outgoing,ho,chance_iff s]
  have play (u : V d) (hk : 1<(record d u).1.1) (i : Fin d.1) (I : ℕ) (hi : (g d).toEFG.InInfo i I u) :
      outgoing d u = true ↔ PS d u i I := by
    have hh := (in_info s i I u).mp hi
    simp only [playerB,hk,decide_true,Bool.true_and,Bool.and_eq_true_iff,decide_eq_true_eq] at hh
    simp only [outgoing,show (record d u).1.1≠0 by omega,show (record d u).1.1≠1 by omega,if_false,hh.1,hh.2]
    exact player_iff s u i I
  constructor
  · rintro ⟨hw,hr⟩
    refine ⟨?_,?_,?_⟩
    · simpa only [← edge_root s] using hw.root_unique
    · intro u
      by_cases hz : (record d u).1.1=0
      · exact (leaf u hz).mpr (fun v l he => hw.leaf_noChild v u l he ((is_leaf s u).mpr hz))
      by_cases ho : (record d u).1.1=1
      · have hc := (is_chance s u).mpr ho
        exact (chance u ho).mpr ⟨fun v l he => hw.chance_label v u l he hc,hw.chance_sum u hc⟩
      · have hk : 1<(record d u).1.1 := by omega
        let i : Fin d.1 := ⟨_,node_id s u hk⟩
        have hi : (g d).toEFG.InInfo i (record d u).1.2.2.2 u := (in_info s _ _ _).mpr (by simp [playerB,hk,i])
        exact (play u hk i _ hi).mpr (hw.player_node u i _ hi)
    · intro i I
      exact (info i I).mpr ⟨hw.info_nonempty i I I.isLt,hr i I⟩
  · rintro ⟨hroot,hrows,hi⟩
    have hout (u : V d) (i : Fin d.1) (I : ℕ) (hu : (g d).toEFG.InInfo i I u) := by
      have hb := (in_info s i I u).mp hu
      have hk : 1<(record d u).1.1 := by
        exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hb).1).1
      exact (play u hk i I hu).mp (hrows u)
    constructor
    · constructor
      · simpa only [edge_root s] using hroot
      · exact ⟨Fin.val,fun v u l he => linked_rank s u v he⟩
      · intro v u l he hu;exact (leaf u ((is_leaf s u).mp hu)).mp (hrows u) v l he
      · intro v u l he hu;exact ((chance u ((is_chance s u).mp hu)).mp (hrows u)).1 v l he
      · intro u hu;exact ((chance u ((is_chance s u).mp hu)).mp (hrows u)).2
      · exact hout
      · intro i I hI;exact ((info i I).mp (hi i ⟨I,hI⟩)).1
    · intro i I u v hu hv
      have hI := (hout u i I hu).1
      exact ((info i I).mp (hi i ⟨I,hI⟩)).2 u v hu hv

private theorem ok_iff (d : Data) : ok d = true ↔ (asThreshold d).Valid := by
  simp only [ok,Bool.and_eq_true_iff,decide_eq_true_eq,allV,ThrData.Valid,EFGData.Valid]
  constructor
  · rintro ⟨⟨⟨⟨⟨ha,ho⟩,hs⟩,hr⟩,hrows⟩,hi⟩
    have hw := (wf_iff (d:=d) hs).mpr ⟨hr,(allV _ _).mpr hrows,hi⟩
    exact ⟨⟨ha,((shape_iff d).mp hs).1,((shape_iff d).mp hs).2,hw⟩,ho⟩
  · rintro ⟨⟨ha,hk,he,hw,hr⟩,ho⟩
    have hs := (shape_iff d).mpr ⟨hk,he⟩
    obtain ⟨root,rows,info⟩ := (wf_iff hs).mp ⟨hw,hr⟩
    exact ⟨⟨⟨⟨⟨ha,ho⟩,hs⟩,root⟩,(allV _ _).mp rows⟩,info⟩
end OptCorrEqEFG.TapeTest
namespace OptCorrEqEFG.TapeTest
open GameTables WalkTables Turing.MultiTapeTM ComputableTidilyInPolyTime
variable {γ : Type} {input : γ ↪ List Bool}
attribute [local fun_prop] pSize pRecord pPar pHist
@[local fun_prop] private theorem pEvery {n : γ → ℕ} {f : γ → ℕ → Bool}
    (hn : ComputableTidilyInPolyTime n input encUnary)
    (hf : ComputableTidilyInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair input encUnary) encBool) :
    ComputableTidilyInPolyTime (fun x => every (n x) (f x)) input encBool :=
  allWithInput (show ComputableTidilyInPolyTime (fun x => List.range (n x)) input (encList encUnary) by fun_prop) hf
@[local fun_prop] private theorem pExists {n : γ → ℕ} {f : γ → ℕ → Bool}
    (hn : ComputableTidilyInPolyTime n input encUnary)
    (hf : ComputableTidilyInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair input encUnary) encBool) :
    ComputableTidilyInPolyTime (fun x => existsB (n x) (f x)) input encBool :=
  anyWithInput (show ComputableTidilyInPolyTime (fun x => List.range (n x)) input (encList encUnary) by fun_prop) hf
@[local fun_prop] private theorem pOne {n : γ → ℕ} {f : γ → ℕ → Bool}
    (hn : ComputableTidilyInPolyTime n input encUnary)
    (hf : ComputableTidilyInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair input encUnary) encBool) :
    ComputableTidilyInPolyTime (fun x => exactlyOne (n x) (f x)) input encBool :=
  decide_eq' (encB:=encUnary) ((length_list encUnary).comp (filterWithInput (show ComputableTidilyInPolyTime (fun x => List.range (n x)) input (encList encUnary) by fun_prop) hf)) (const 1)
@[local fun_prop] private theorem pQle {f g : γ → ℚ} (hf : ComputableTidilyInPolyTime f input Encoding.encRat)
    (hg : ComputableTidilyInPolyTime g input Encoding.encRat) :
    ComputableTidilyInPolyTime (fun x => decide (f x ≤ g x)) input encBool :=
  (ComputableInPolyTime.rat_le' (.of_tidy hf) (.of_tidy hg)).tidy
@[local fun_prop] private theorem pQsum {l : γ → List ℚ} (hl : ComputableTidilyInPolyTime l input (encList Encoding.encRat)) :
    ComputableTidilyInPolyTime (fun x => (l x).sum) input Encoding.encRat :=
  (ComputableInPolyTime.rat_sum' (.of_tidy hl)).tidy
@[local fun_prop] private theorem pnI {d : γ → Data} {i : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hi : ComputableTidilyInPolyTime i input encUnary)
    : ComputableTidilyInPolyTime (fun x => nI (d x) (i x)) input encUnary := by
  unfold nI
  have hl : ComputableTidilyInPolyTime (fun x => (d x).2.1) input (encList (encList encUnary)) := by fun_prop
  have h := WalkTables.lookupT [] hl hi
  exact (length_list encUnary).comp h
@[local fun_prop] private theorem pnA {d : γ → Data} {i I : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hi : ComputableTidilyInPolyTime i input encUnary)
    (hI : ComputableTidilyInPolyTime I input encUnary)
    : ComputableTidilyInPolyTime (fun x => nA (d x) (i x) (I x)) input encUnary := by
  unfold nA
  have hl : ComputableTidilyInPolyTime (fun x => (d x).2.1) input (encList (encList encUnary)) := by fun_prop
  have h := WalkTables.lookupT [] hl hi
  exact WalkTables.lookupT 0 h hI
@[local fun_prop] private theorem prootB {d : γ → Data} {v : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hv : ComputableTidilyInPolyTime v input encUnary)
    : ComputableTidilyInPolyTime (fun x => rootB (d x) (v x)) input encBool := by
  unfold rootB
  try dsimp only
  apply decide_eq' (encB:=encUnary) <;> fun_prop
@[local fun_prop] private theorem pchildB {d : γ → Data} {u v : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hu : ComputableTidilyInPolyTime u input encUnary)
    (hv : ComputableTidilyInPolyTime v input encUnary)
    : ComputableTidilyInPolyTime (fun x => childB (d x) (u x) (v x)) input encBool := by
  unfold childB
  try dsimp only
  apply decide_eq' (encB:=encUnary) <;> fun_prop
@[local fun_prop] private theorem pplayerB {d : γ → Data} {i I v : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hi : ComputableTidilyInPolyTime i input encUnary)
    (hI : ComputableTidilyInPolyTime I input encUnary)
    (hv : ComputableTidilyInPolyTime v input encUnary)
    : ComputableTidilyInPolyTime (fun x => playerB (d x) (i x) (I x) (v x)) input encBool := by
  unfold playerB
  try dsimp only
  repeat first | apply bool_and' | apply unary_lt' | apply decide_eq' (encB:=encUnary) | fun_prop
@[local fun_prop] private theorem pactionB {d : γ → Data} {u a v : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hu : ComputableTidilyInPolyTime u input encUnary)
    (ha : ComputableTidilyInPolyTime a input encUnary)
    (hv : ComputableTidilyInPolyTime v input encUnary)
    : ComputableTidilyInPolyTime (fun x => actionB (d x) (u x) (a x) (v x)) input encBool := by
  unfold actionB
  try dsimp only
  repeat first | apply bool_and' | apply unary_lt' | apply decide_eq' (encB:=encUnary) | fun_prop
@[local fun_prop] private theorem pshapeB {d : γ → Data} {v : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hv : ComputableTidilyInPolyTime v input encUnary)
    : ComputableTidilyInPolyTime (fun x => shapeB (d x) (v x)) input encBool := by
  unfold shapeB
  try dsimp only
  fun_prop
@[local fun_prop] private theorem pchanceRow {d : γ → Data} {u : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hu : ComputableTidilyInPolyTime u input encUnary)
    : ComputableTidilyInPolyTime (fun x => chanceRow (d x) (u x)) input encBool := by
  unfold chanceRow
  try dsimp only
  fun_prop
@[local fun_prop] private theorem pplayerRow {d : γ → Data} {u i I : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hu : ComputableTidilyInPolyTime u input encUnary)
    (hi : ComputableTidilyInPolyTime i input encUnary)
    (hI : ComputableTidilyInPolyTime I input encUnary)
    : ComputableTidilyInPolyTime (fun x => playerRow (d x) (u x) (i x) (I x)) input encBool := by
  unfold playerRow
  try dsimp only
  fun_prop
@[local fun_prop] private theorem poutgoing {d : γ → Data} {u : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hu : ComputableTidilyInPolyTime u input encUnary)
    : ComputableTidilyInPolyTime (fun x => outgoing (d x) (u x)) input encBool := by
  unfold outgoing
  try dsimp only
  fun_prop
@[local fun_prop] private theorem pinfoB {d : γ → Data} {i I : γ → ℕ} (hd : ComputableTidilyInPolyTime d input encData)
    (hi : ComputableTidilyInPolyTime i input encUnary)
    (hI : ComputableTidilyInPolyTime I input encUnary)
    : ComputableTidilyInPolyTime (fun x => infoB (d x) (i x) (I x)) input encBool := by
  unfold infoB
  try dsimp only
  fun_prop
@[local fun_prop] private theorem pok {d : γ → Data}  (hd : ComputableTidilyInPolyTime d input encData)
    : ComputableTidilyInPolyTime (fun x => ok (d x) ) input encBool := by
  unfold ok
  try dsimp only
  fun_prop
end OptCorrEqEFG.TapeTest

open OptCorrEqEFG OptCorrEqEFG.GameTables OptCorrEqEFG.TapeTest Turing.MultiTapeTM in
theorem solution :
    ∃ ok : Data → Bool, ComputableTidilyInPolyTime ok encData encBool ∧
      ∀ d : Data, ok d = true ↔ (asThreshold d).Valid := ⟨ok, pok ComputableTidilyInPolyTime.id', ok_iff⟩
