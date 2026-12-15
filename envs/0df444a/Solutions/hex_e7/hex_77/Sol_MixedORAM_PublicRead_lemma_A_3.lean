-- Prove2me | solution 1 for MixedORAM.PublicRead.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:04:46.082627+00:00
-- url     : https://prove2.me/submissions/b163aa29-6056-4177-942d-b6d37c18d238

import Definitions.hex_3b.hex_d4.Def_KarpLiptonOM_Circuit_eval
import Definitions.hex_c3.hex_da.Def_KarpLiptonOM_OracleTM_step
import Definitions.hex_32.hex_82.Def_MixedORAM_PublicRead_CompPrivacy
import Definitions.hex_ab.hex_08.Def_LaconicBarrier_PolyTimeOn

/- CrossingCircuitCompiler -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

/-- A Boolean formula whose leaves name existing wires. -/
inductive Expr
  | lit (b : Bool)
  | wire (i : ℕ)
  | neg (p : Expr)
  | conj (p q : Expr)
  | disj (p q : Expr)

def Expr.eval (v : List Bool) : Expr → Bool
  | .lit b => b
  | .wire i => v.getD i false
  | .neg p => !(p.eval v)
  | .conj p q => p.eval v && q.eval v
  | .disj p q => p.eval v || q.eval v

def Expr.cost : Expr → ℕ
  | .lit _ | .wire _ => 1
  | .neg p => p.cost+1
  | .conj p q | .disj p q => p.cost+q.cost+1

def Expr.Valid (n : ℕ) : Expr → Prop
  | .wire i => i<n
  | .lit _ => True
  | .neg p => p.Valid n
  | .conj p q | .disj p q => p.Valid n ∧ q.Valid n

/-- Compile a formula using its starting wire count. Every formula emits
at least one gate; its last gate holds the result. -/
def Expr.emit (p : Expr) (n : ℕ) : List Gate := match p with
  | .lit b => [.const b]
  | .wire i => [.and i i]
  | .neg u => u.emit n ++ [.not (n+u.cost-1)]
  | .conj u v => u.emit n ++ v.emit (n+u.cost) ++ [.and (n+u.cost-1) (n+u.cost+v.cost-1)]
  | .disj u v => u.emit n ++ v.emit (n+u.cost) ++ [.or (n+u.cost-1) (n+u.cost+v.cost-1)]

private def step (v : List Bool) (g : Gate) := v ++ [match g with
  | .const b => b
  | .not i => !(v.getD i false)
  | .and i j => v.getD i false && v.getD j false
  | .or i j => v.getD i false || v.getD j false]

private def Ordered (n : ℕ) (gs : List Gate) :=
  ∀ (j : ℕ) (hj : j<gs.length), ∀ i∈gs[j].refs, i<n+j

private theorem ordered_append {n : ℕ} {x y : List Gate} (hx : Ordered n x) (hy : Ordered (n+x.length) y) :
    Ordered n (x++y) := by
  intro j hj i hi
  by_cases h : j<x.length
  · rw [List.getElem_append_left h] at hi; exact hx j h i hi
  · rw [List.getElem_append_right (by omega : x.length≤j)] at hi
    simp only [List.length_append] at hj
    have := hy (j-x.length) (by omega) i hi; omega

private theorem ordered_one {n : ℕ} {g : Gate} (h : ∀ i∈g.refs, i<n) : Ordered n [g] := by
  intro j hj i hi
  have : j=0 := by simpa using hj
  subst j; exact h i hi

theorem Expr.emit_length (p : Expr) (n : ℕ) : (p.emit n).length=p.cost := by
  induction p generalizing n <;> simp [emit,cost, Nat.add_assoc, *]

private theorem Expr.cost_pos (p : Expr) : 0<p.cost := by cases p <;> simp [cost]

private theorem Expr.mono {n m : ℕ} (p : Expr) (h : n ≤ m) (v : p.Valid n) : p.Valid m := by
  induction p with
  | wire i => exact Nat.lt_of_lt_of_le v h
  | lit b => trivial
  | neg p ih => exact ih v
  | conj p q ih jh | disj p q ih jh => exact ⟨ih v.1,jh v.2⟩

theorem Expr.emit_ordered (p : Expr) (n : ℕ) (ok : p.Valid n) : Ordered n (p.emit n) := by
  induction p generalizing n with
  | lit b => apply ordered_one; simp [Gate.refs]
  | wire i => apply ordered_one; simpa [Gate.refs,Valid] using ok
  | neg p ih =>
    apply ordered_append (ih n ok); apply ordered_one
    simp [Gate.refs,emit_length]; have := p.cost_pos; omega
  | conj p q ih jh | disj p q ih jh =>
    apply ordered_append
    · apply ordered_append (ih n ok.1)
      rw [emit_length]; exact jh _ (q.mono (by omega) ok.2)
    · apply ordered_one; simp [Gate.refs,emit_length]
      have := p.cost_pos; have := q.cost_pos; omega

private theorem stable (p : Expr) (v extra : List Bool) (h : p.Valid v.length) :
    p.eval (v++extra)=p.eval v := by
  induction p with
  | wire i => simp [Expr.eval,List.getD_eq_getElem?_getD,List.getElem?_append_left h]
  | lit b => rfl
  | neg p ih => exact congrArg (!·) (ih h)
  | conj _ _ ih jh | disj _ _ ih jh => simp [Expr.eval,ih h.1,jh h.2]

/-- Appending gates preserves every previous wire and writes the formula's
value at the last wire. -/
private theorem meaning (p : Expr) (v : List Bool) (h : p.Valid v.length) :
    ∃ mid : List Bool, mid.length+1=p.cost ∧
      (p.emit v.length).foldl step v = v++mid++[p.eval v] := by
  induction p generalizing v with
  | lit b => exact ⟨[],rfl,by simp [Expr.emit,Expr.eval,step]⟩
  | wire i => exact ⟨[],rfl,by simp [Expr.emit,Expr.eval,step]⟩
  | neg p ih =>
    obtain ⟨xs,hx,eq⟩ := ih v h
    refine ⟨xs++[p.eval v],by simp [Expr.cost,hx],?_⟩
    simp only [Expr.emit,List.foldl_append,eq,List.foldl_cons,List.foldl_nil,step,Expr.eval]
    rw [show v.length+p.cost-1=(v++xs).length by simp; omega]
    simp [List.getD_eq_getElem?_getD,List.append_assoc]
  | conj p q ih jh | disj p q ih jh =>
    obtain ⟨xs,hx,eq⟩ := ih v h.1
    let v' := v++xs++[p.eval v]
    have len : v'.length=v.length+p.cost := by simp [v'] <;> omega
    have inc : v.length≤v'.length := by omega
    obtain ⟨ys,hy,ey⟩ := jh v' (q.mono inc h.2)
    have st : q.eval v'=q.eval v := by simpa [v',List.append_assoc] using stable q v (xs++[p.eval v]) h.2
    let ys' := xs++[p.eval v]++ys++[q.eval v]
    refine ⟨ys',by simp [ys',Expr.cost]; omega,?_⟩
    simp only [Expr.emit,List.foldl_append,eq,← len,ey,st,List.foldl_cons,List.foldl_nil,step,Expr.eval]
    have idx : v.length+p.cost-1=(v++xs).length := by simp; omega
    have idy : v'.length+q.cost-1=(v'++ys).length := by simp; omega
    simp only [← len] at idx
    rw [idx,idy]
    have first : (v'++ys++[q.eval v]).getD (v++xs).length false=p.eval v := by
      rw [List.getD_append _ _ _ _ (by simp [v'] <;> omega),List.getD_append _ _ _ _ (by simp [v'])]
      simp [v',List.getD_eq_getElem?_getD]
    have last : (v'++ys++[q.eval v]).getD (v'++ys).length false=q.eval v := by
      simp [List.getD_eq_getElem?_getD]
    rw [show (q.emit v'.length).foldl step (v++xs++[p.eval v]) = v'++ys++[q.eval v] by simpa only [st] using ey,first,last]
    simp [ys',v',List.append_assoc]

def Expr.rename (f : ℕ → ℕ) : Expr → Expr
  | .lit b => .lit b
  | .wire i => .wire (f i)
  | .neg p => .neg (p.rename f)
  | .conj p q => .conj (p.rename f) (q.rename f)
  | .disj p q => .disj (p.rename f) (q.rename f)

private theorem rename_cost (p : Expr) (f : ℕ → ℕ) : (p.rename f).cost=p.cost := by
  induction p <;> simp [Expr.rename,Expr.cost, *]

private theorem rename_valid (p : Expr) {n m : ℕ} (f : ℕ → ℕ) (h : p.Valid n)
    (ok : ∀ i<n, f i < m) : (p.rename f).Valid m := by
  induction p with
  | lit b => trivial
  | wire i => exact ok i h
  | neg p ih => exact ih h
  | conj p q ih jh | disj p q ih jh => exact ⟨ih h.1,jh h.2⟩

private theorem rename_eval (p : Expr) (f : ℕ → ℕ) (v w : List Bool) (h : p.Valid v.length)
    (ok : ∀ i<v.length, w.getD (f i) false=v.getD i false) :
    (p.rename f).eval w=p.eval v := by
  induction p with
  | lit b => rfl
  | wire i => exact ok i h
  | neg p ih => exact congrArg (!·) (ih h)
  | conj p q ih jh | disj p q ih jh => simp [Expr.eval,Expr.rename,ih h.1,jh h.2]

def rowsEval (v : List Bool) (rows : List Expr) := rows.foldl (fun u p => u++[p.eval u]) v

def rowsValid (n : ℕ) (rows : List Expr) := ∀ i (h : i<rows.length), rows[i].Valid (n+i)

private theorem length_run (gs : List Gate) (v : List Bool) :
    (gs.foldl step v).length=v.length+gs.length := by
  induction gs generalizing v with
  | nil => simp
  | cons g gs ih => simp [List.foldl,ih,step]; omega

private theorem compileAux (rows : List Expr) {n m : ℕ} (ok : rowsValid n rows)
    (f : ℕ → ℕ) (bound : ∀ i<n, f i < m) :
    ∃ gs : List Gate, ∃ out : ℕ → ℕ, Ordered m gs ∧ gs.length=(rows.map Expr.cost).sum ∧
      (∀ i<n+rows.length, out i < m+gs.length) ∧
      ∀ (v w : List Bool), v.length=n → w.length=m →
      (∀ i<n, w.getD (f i) false=v.getD i false) → ∀ i<n+rows.length,
        (gs.foldl step w).getD (out i) false=(rowsEval v rows).getD i false := by
  induction rows generalizing n m f with
  | nil =>
    exact ⟨[],f,by simp [Ordered],rfl,by simpa using bound,by
      intro v w hv hw agree; simpa [rowsEval] using agree⟩
  | cons p ps ih =>
    have valid := ok 0 (by simp)
    change p.Valid (n+0) at valid
    let q := p.rename f
    let gs := q.emit m
    have len : gs.length=p.cost := (q.emit_length m).trans (rename_cost ..)
    let loc (i : ℕ) := if i=n then m+p.cost-1 else f i
    have room : ∀ i<n+1, loc i < m+p.cost := by
      intro i hi; dsimp [loc]; split_ifs with h
      · have := p.cost_pos; omega
      · have := bound i (by omega); omega
    have tail : rowsValid (n+1) ps := by
      intro i hi; have hh := ok (i+1) (by simp; omega)
      change (ps[i]).Valid (n+(i+1)) at hh; convert hh using 1 <;> omega
    obtain ⟨rest,out,ord,size,endb,meaning'⟩ := ih tail loc room
    refine ⟨gs++rest,out,ordered_append (q.emit_ordered _ (rename_valid _ _ valid bound)) (by simpa [len] using ord),
      by simp [len,size],by simpa [len,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using endb,?_⟩
    intro v w hv hw agree i hi
    obtain ⟨mid,hmid,hm⟩ := meaning q w (by rw [hw]; exact rename_valid _ _ valid bound)
    have sem := rename_eval p f v w (hv ▸ valid) (by simpa [hv] using agree)
    have eq : gs.foldl step w = w++mid++[p.eval v] := by simpa [gs,q,hw,sem] using hm
    rw [List.foldl_append]
    apply meaning' (v++[p.eval v]) (gs.foldl step w) (by simp [hv]) (by simp [length_run,hw,len]) _ i (by simp at hi; omega)
    intro j hj; by_cases h : j=n
    · subst j; simp only [loc,if_pos rfl,eq]
      have last : m+p.cost-1=(w++mid).length := by rw [rename_cost] at hmid; simp [hw]; omega
      rw [last,← hv]; simp [List.getD_eq_getElem?_getD]
    · have hj' : j<n := by omega
      simp only [loc,if_neg h,eq]
      rw [List.getD_append _ _ _ _ (by simp [hw]; have := bound j hj'; omega),
        List.getD_append _ _ _ _ (hw ▸ bound j hj'),List.getD_append _ _ _ _ (hv ▸ hj')]
      exact agree j hj'

/-- A table of formulas may refer to inputs and any earlier row. Compiling
the table pays the sum of the individual formula sizes, even for shared rows.
One final gate copies the selected logical output. -/
theorem compile_rows (n : ℕ) (rows : List Expr) (ok : rowsValid n rows) (i : ℕ) (hi : i<n+rows.length) :
    ∃ C : Circuit n, C.gates.length=(rows.map Expr.cost).sum+1 ∧
      ∀ v : List Bool, v.length=n → C.eval v = (rowsEval v rows).getD i false := by
  obtain ⟨gs,out,ord,size,bound,sem⟩ := compileAux rows ok id (fun _ h => h)
  let copy := Gate.and (out i) (out i)
  let C : Circuit n := ⟨gs++[copy],ordered_append ord (ordered_one (by simpa [copy,Gate.refs] using bound i hi))⟩
  refine ⟨C,by simp [C,size],?_⟩
  intro v hv
  have eq := sem v v hv hv (fun _ _ => rfl) i hi
  change (((gs++[copy]).foldl step v).drop v.length).getLastD false = _
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,step,copy,Bool.and_self]
  rw [List.drop_append_of_le_length (by rw [length_run]; omega)]
  simpa [step] using eq

/-- Unroll a finite table whose rows refer only to inputs and earlier rows.
The invariant supplies the intended value of every logical wire as a
function of the original input. -/
theorem compile_table (n count limit : ℕ) (row : ℕ → Expr) (value : List Bool → ℕ → Bool)
    (valid : ∀ i<count, (row i).Valid (n+i)) (cost : ∀ i<count, (row i).cost≤limit)
    (inputs : ∀ v : List Bool, v.length=n → ∀ i<n, value v i=v.getD i false)
    (correct : ∀ v : List Bool, v.length=n → ∀ i<count, ∀ w : List Bool, w.length=n+i →
      (∀ j<n+i, w.getD j false=value v j) → (row i).eval w=value v (n+i))
    (j : ℕ) (hj : j<n+count) :
    ∃ C : Circuit n, C.gates.length≤count*limit+1 ∧ ∀ v : List Bool, v.length=n → C.eval v=value v j := by
  let rows (t : ℕ) := (List.range t).map row
  have snoc (i : ℕ) : rows (i+1)=rows i++[row i] := by simp [rows,List.range_succ]
  have len (i : ℕ) : (rows i).length=i := by simp [rows]
  have bound (t : ℕ) (ht : t≤count) : ((rows t).map Expr.cost).sum≤t*limit := by
    induction t with
    | zero => simp [rows]
    | succ t ih =>
      rw [snoc,List.map_append,List.sum_append,Nat.succ_mul]
      simpa using Nat.add_le_add (ih (by omega)) (cost t (by omega))
  have laws (v : List Bool) (hv : v.length=n) (t : ℕ) (ht : t≤count) :
      (rowsEval v (rows t)).length=n+t ∧
      ∀ i<n+t, (rowsEval v (rows t)).getD i false=value v i := by
    induction t with
    | zero => simpa [rows,rowsEval,hv] using (show v.length=n ∧ ∀ i<n, v.getD i false=value v i from
        ⟨hv,fun i hi => (inputs v hv i hi).symm⟩)
    | succ t ih =>
      obtain ⟨ll,agree⟩ := ih (by omega)
      let w := rowsEval v (rows t)
      change w.length=n+t at ll
      have he := correct v hv t (by omega) w ll agree
      rw [snoc]; simp only [rowsEval,List.foldl_append,List.foldl_cons,List.foldl_nil]; change (w++[(row t).eval w]).length=_ ∧ _
      constructor
      · simp only [List.length_append,List.length_singleton,ll]; omega
      · intro i hi; change (w++[_]).getD i false=_
        by_cases h : i<n+t
        · rw [List.getD_append _ _ _ _ (by change i<w.length; omega)]; exact agree i h
        · have eq : i=n+t := by omega
          rw [eq,← ll,List.getD_eq_getElem?_getD,List.getElem?_concat_length]
          change (row t).eval w=value v w.length; rw [ll]; exact he
  have wf : rowsValid n (rows count) := by
    intro i hi
    simpa [rows] using valid i (by simpa [rows] using hi)
  obtain ⟨C,size,output⟩ := compile_rows n (rows count) wf j (by simpa [len] using hj)
  exact ⟨C,by rw [size]; exact Nat.add_le_add_right (bound count le_rfl) 1,
    fun v hv => (output v hv).trans ((laws v hv count le_rfl).2 j hj)⟩

end MixedORAM.PublicRead.CrossingCircuit
end

/- CutoffMachineStep -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.MachineCircuit
open KarpLiptonOM MixedORAM.PublicRead.CrossingCircuit

inductive Position where
  | head
  | left (i : ℕ)
  | right (i : ℕ)
  deriving DecidableEq

def Position.radius : Position → ℕ
  | .head => 0
  | .left i | .right i => i+1

def Position.read {Γ : Type} (t : Tape Γ) : Position → Option Γ
  | .head => t.head
  | .left i => t.left[i]?.join
  | .right i => t.right[i]?.join

inductive Test (M : OracleTM) where
  | state (q : M.Q)
  | cell (query : Bool) (atPos : Position) (sym : Option M.Γ)
  deriving DecidableEq

def Test.radius {M : OracleTM} : Test M → ℕ
  | .state _ => 0
  | .cell _ p _ => p.radius

def Test.read {M : OracleTM} (cfg : M.Cfg) : Test M → Bool
  | .state q => decide (cfg.state=q)
  | .cell query p sym => decide (p.read (if query then cfg.query else cfg.work)=sym)

private def beforeMove (dir : CookPvsNP.Move) : Position → Option Position
  | .head => some (match dir with | .left => .left 0 | .right => .right 0)
  | .left i =>
    match dir, i with
    | .left, j => some (.left (j+1))
    | .right, 0 => none
    | .right, j+1 => some (.left j)
  | .right i =>
    match dir, i with
    | .right, j => some (.right (j+1))
    | .left, 0 => none
    | .left, j+1 => some (.right j)

private theorem before_spec {Γ : Type} (t : Tape Γ) (s : Option Γ) (dir : CookPvsNP.Move)
    (p : Position) : p.read (t.move s dir) =
      ((beforeMove dir p).map (Position.read t)).getD s := by
  cases t with | mk l h r =>
   cases dir <;> cases p with
   | head => cases l <;> cases r <;> rfl
   | left i => cases i <;> cases l <;> cases r <;> rfl
   | right i => cases i <;> cases l <;> cases r <;> rfl

private theorem before_radius (d : CookPvsNP.Move) (p t : Position)
    (h : beforeMove d p = some t) : t.radius ≤ p.radius+1 := by
  cases d <;> cases p with
  | head => simp [beforeMove] at h; subst t; decide
  | left i => cases i <;> simp [beforeMove] at h <;> subst t <;> simp [Position.radius]
  | right i => cases i <;> simp [beforeMove] at h <;> subst t <;> simp [Position.radius]

abbrev Control (M : OracleTM) := M.Q × Option M.Γ × Option M.Γ

private def source (M : OracleTM) (ctl : Control M) (target : Test M) : Sum Bool (Test M) :=
  if ctl.1=M.qaccept ∨ ctl.1=M.qreject then .inr target
  else if ctl.1=M.qquery then
    match target with
    | .state q => .inl (decide (M.qno=q))
    | .cell _ _ _ => .inr target
  else
    let step := M.δ ctl.1 ctl.2.1 ctl.2.2
    match target with
    | .state q => .inl (decide (step.1=q))
    | .cell query p sym =>
      let action := if query then step.2.2 else step.2.1
      match beforeMove action.2 p with
      | some old => .inr (.cell query old sym)
      | none => .inl (decide (action.1=sym))

private theorem source_radius (M : OracleTM) (ctl : Control M) (t old : Test M)
    (h : source M ctl t = .inr old) : old.radius ≤ t.radius+1 := by
  unfold source at h
  split at h
  · cases h; omega
  split at h
  · cases t <;> simp_all
  · cases t with
    | state => simp at h
    | cell b p s =>
      dsimp only at h
      split at h <;> rename_i he
      · cases h; exact before_radius _ _ _ he
      · cases h

private theorem source_spec (M : OracleTM) (c : M.Cfg) (t : Test M) :
    (source M (c.state,c.work.head,c.query.head) t).elim id (Test.read c) =
      t.read (M.step ∅ c) := by
  classical
  by_cases stop : c.state=M.qaccept ∨ c.state=M.qreject
  · simp [source,OracleTM.step,stop]
  by_cases query : c.state=M.qquery
  · have rest : ¬(M.qquery=M.qaccept ∨ M.qquery=M.qreject) := query ▸ stop
    cases t <;> simp [source,OracleTM.step,stop,query,rest,Test.read]
  cases t with
  | state => simp [source,OracleTM.step,stop,query,Test.read]
  | cell b p sym =>
    cases b <;> simp only [source,stop,query,if_false,if_true,OracleTM.step,Test.read,
      Bool.false_eq_true,before_spec]
    all_goals split <;> rename_i h <;> simp [h,Test.read]


private def guard {M : OracleTM} (wire : Test M → ℕ) (ctl : Control M) : Expr :=
  .conj (.wire (wire (.state ctl.1)))
    (.conj (.wire (wire (.cell false .head ctl.2.1))) (.wire (wire (.cell true .head ctl.2.2))))

private def rowTerm (M : OracleTM) (wire : Test M → ℕ) (t : Test M) (ctl : Control M) : Expr :=
  .conj (guard wire ctl) ((source M ctl t).elim Expr.lit (fun old => Expr.wire (wire old)))

private def disjoin : List Expr → Expr
  | [] => .lit false
  | x::xs => .disj x (disjoin xs)

private theorem disjoin_spec (xs : List Expr) (n : ℕ)
    (ok : ∀ p∈xs, p.Valid n ∧ p.cost≤7) :
    (disjoin xs).Valid n ∧ (disjoin xs).cost ≤ 8*xs.length+1 := by
  induction xs with
  | nil => exact ⟨trivial,by decide⟩
  | cons p ps ih =>
    obtain ⟨v,k⟩ := ok p (by simp)
    obtain ⟨vs,ks⟩ := ih (fun q h => ok q (by simp [h]))
    exact ⟨⟨v,vs⟩, by simp only [disjoin,Expr.cost,List.length_cons]; omega⟩

private theorem disjoin_true (xs : List Expr) (v : List Bool) :
    (disjoin xs).eval v=true ↔ ∃ p∈xs, p.eval v=true := by
  induction xs with
  | nil => simp [disjoin,Expr.eval]
  | cons p ps ih => simp [disjoin,Expr.eval,ih]

/-- One transition row reads the state, both scanned symbols and at most
one neighboring cell per control case. Its cost depends only on the fixed
machine. Each input wire comes from within one additional tape square. -/
theorem machine_step_row (M : OracleTM) (t : Test M) (n : ℕ) (wire : Test M → ℕ)
    (valid : ∀ x : Test M, x.radius ≤ t.radius+1 → wire x<n) :
    ∃ p : Expr, p.Valid n ∧ p.cost ≤ 8*Fintype.card (Control M)+1 ∧
      ∀ (v : List Bool) (c : M.Cfg),
        (∀ x : Test M, x.radius ≤ t.radius+1 → v.getD (wire x) false=x.read c) →
        p.eval v=t.read (M.step ∅ c) := by
  classical
  let cs := (Finset.univ : Finset (Control M)).toList
  let xs := cs.map (rowTerm M wire t)
  have allc (x : Control M) : x ∈ cs := by simp [cs]
  have count : xs.length=Fintype.card (Control M) := by simp [xs,cs]
  have term (ctl : Control M) : (rowTerm M wire t ctl).Valid n ∧ (rowTerm M wire t ctl).cost ≤ 7 := by
    have g : (guard wire ctl).Valid n :=
      ⟨valid _ (Nat.zero_le _), valid _ (Nat.zero_le _), valid _ (Nat.zero_le _)⟩
    cases h : source M ctl t with
    | inl b => exact ⟨by simpa [rowTerm,h,Expr.Valid] using g,by simp [rowTerm,h,guard,Expr.cost]⟩
    | inr old => exact ⟨by simpa [rowTerm,h,Expr.Valid] using And.intro g (valid old (source_radius _ _ _ _ h)),
                        by simp [rowTerm,h,guard,Expr.cost]⟩
  obtain ⟨pv,pc⟩ := disjoin_spec xs n (by
    intro p hp
    obtain ⟨ctl,_,rfl⟩ := List.mem_map.mp hp
    exact term ctl)
  refine ⟨disjoin xs,pv,by simpa [count] using pc,?_⟩
  intro v c signals
  let actual : Control M := (c.state,c.work.head,c.query.head)
  have match_ctl (ctl : Control M) : (guard wire ctl).eval v=true ↔ ctl=actual := by
    rcases ctl with ⟨q,w,r⟩
    simp only [guard,Expr.eval,Bool.and_eq_true]
    rw [signals (.state q) (Nat.zero_le _),signals (.cell false .head w) (Nat.zero_le _),
      signals (.cell true .head r) (Nat.zero_le _)]
    simp [Test.read,Position.read,actual,eq_comm]
  have branch : ((source M actual t).elim Expr.lit (fun x => Expr.wire (wire x))).eval v =
      t.read (M.step ∅ c) := by
    rw [←source_spec M c t]
    change _ = (source M actual t).elim id (Test.read c)
    cases h : source M actual t with
    | inl => rfl
    | inr x => exact signals x (source_radius _ _ _ _ h)
  apply Bool.eq_iff_iff.mpr
  rw [disjoin_true]
  constructor
  · rintro ⟨p,hp,pass⟩
    obtain ⟨ctl,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hg,hb⟩ := Bool.and_eq_true_iff.mp pass
    obtain rfl := (match_ctl ctl).mp hg
    exact branch.symm.trans hb
  · intro bit
    refine ⟨rowTerm M wire t actual,List.mem_map.mpr ⟨actual,allc _,rfl⟩,?_⟩
    exact Bool.and_eq_true_iff.mpr ⟨(match_ctl actual).mpr rfl,branch.trans bit⟩

end MixedORAM.PublicRead.MachineCircuit
end

/- CutoffCircuitLayers -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

private theorem compile_on {α : Type} (n count limit : ℕ) (input : α → List Bool) (lenIn : ∀ a, (input a).length=n) (row : ℕ → Expr) (value : α → ℕ → Bool)
    (valid : ∀ i<count, (row i).Valid (n+i)) (cost : ∀ i<count, (row i).cost≤limit)
    (inputs : ∀ a i, i<n → value a i=(input a).getD i false)
    (correct : ∀ a, ∀ i<count, ∀ w : List Bool, w.length=n+i →
      (∀ j<n+i, w.getD j false=value a j) → (row i).eval w=value a (n+i))
    (j : ℕ) (hj : j<n+count) :
    ∃ C : Circuit n, C.gates.length≤count*limit+1 ∧ ∀ a, C.eval (input a)=value a j := by
  let rows (t : ℕ) := (List.range t).map row
  have snoc (i : ℕ) : rows (i+1)=rows i++[row i] := by simp [rows,List.range_succ]
  have len (i : ℕ) : (rows i).length=i := by simp [rows]
  have bound (t : ℕ) (ht : t≤count) : ((rows t).map Expr.cost).sum≤t*limit := by
    induction t with
    | zero => simp [rows]
    | succ t ih =>
      rw [snoc,List.map_append,List.sum_append,Nat.succ_mul]
      simpa using Nat.add_le_add (ih (by omega)) (cost t (by omega))
  have laws (a : α) (t : ℕ) (ht : t≤count) :
      (rowsEval (input a) (rows t)).length=n+t ∧
      ∀ i<n+t, (rowsEval (input a) (rows t)).getD i false=value a i := by
    induction t with
    | zero => simpa [rows,rowsEval,lenIn] using (show (input a).length=n ∧ ∀ i<n, (input a).getD i false=value a i from
        ⟨lenIn a,fun i hi => (inputs a i hi).symm⟩)
    | succ t ih =>
      obtain ⟨ll,agree⟩ := ih (by omega)
      let w := rowsEval (input a) (rows t)
      change w.length=n+t at ll
      have he := correct a t (by omega) w ll agree
      rw [snoc]; simp only [rowsEval,List.foldl_append,List.foldl_cons,List.foldl_nil]; change (w++[(row t).eval w]).length=_ ∧ _
      constructor
      · simp only [List.length_append,List.length_singleton,ll]; omega
      · intro i hi; change (w++[_]).getD i false=_
        by_cases h : i<n+t
        · rw [List.getD_append _ _ _ _ (by change i<w.length; omega)]; exact agree i h
        · have eq : i=n+t := by omega
          rw [eq,← ll,List.getD_eq_getElem?_getD,List.getElem?_concat_length]
          change (row t).eval w=value a w.length; rw [ll]; exact he
  have wf : rowsValid n (rows count) := by
    intro i hi
    simpa [rows] using valid i (by simpa [rows] using hi)
  obtain ⟨C,size,output⟩ := compile_rows n (rows count) wf j (by simpa [len] using hj)
  exact ⟨C,by rw [size]; exact Nat.add_le_add_right (bound count le_rfl) 1,
    fun a => (output (input a) (lenIn a)).trans ((laws a count le_rfl).2 j hj)⟩

/-- Compile a rectangular collection of synchronous layers. The invariant
is indexed by witnesses for the admissible inputs, which need not be
decidable or injectively encoded. -/
theorem compile_clock_layers {α : Type} (n B rounds limit : ℕ) (pos : 0<B)
    (input : α → List Bool) (lenIn : ∀ a, (input a).length=n)
    (state : α → ℕ → Fin B → Bool)
    (row : (h : ℕ) → Fin B → Expr)
    (valid : ∀ h≤rounds, ∀ j, (row h j).Valid (n+h*B))
    (cost : ∀ h≤rounds, ∀ j, (row h j).cost≤limit)
    (init : ∀ a j (w : List Bool), (∀ i<n, w.getD i false=(input a).getD i false) →
      (row 0 j).eval w=state a 0 j)
    (next : ∀ a h, h<rounds → ∀ j (w : List Bool),
      (∀ l : Fin B, w.getD (n+h*B+l.val) false=state a h l) →
      (row (h+1) j).eval w=state a (h+1) j) (out : Fin B) :
    ∃ C : Circuit n, C.gates.length≤((rounds+1)*B)*limit+1 ∧
      ∀ a, C.eval (input a)=state a rounds out := by
  let ix := fun i : ℕ => (⟨i%B,Nat.mod_lt _ pos⟩ : Fin B)
  let count := (rounds+1)*B
  let val := fun a i => if i<n then (input a).getD i false else state a ((i-n)/B) (ix (i-n))
  have level {i : ℕ} (hi : i<count) : i/B ≤ rounds := by
    have := (Nat.div_lt_iff_lt_mul pos).2 hi
    omega
  have earlier (p : Expr) (x y : ℕ) (h : x≤y) (ok : p.Valid x) : p.Valid y := by
    induction p with
    | lit => trivial
    | wire => exact Nat.lt_of_lt_of_le ok h
    | neg p ih => exact ih ok
    | conj p q ih jh | disj p q ih jh => exact ⟨ih ok.1,jh ok.2⟩
  have splitIndex (h : ℕ) (l : Fin B) :
      (h*B+l.val)/B=h ∧ ix (h*B+l.val)=l := by
    constructor
    · rw [Nat.mul_comm h B,Nat.mul_add_div pos,Nat.div_eq_of_lt l.isLt,Nat.add_zero]
    · apply Fin.ext; simp [ix,Nat.add_mod,Nat.mod_eq_of_lt l.isLt]
  have outlt : n+rounds*B+out.val<n+count := by dsimp [count]; rw [Nat.succ_mul]; omega
  obtain ⟨C,size,ev⟩ := compile_on n count limit input lenIn (fun i => row (i/B) (ix i)) val
    (fun i hi => earlier _ _ _ (Nat.add_le_add_left (Nat.div_mul_le_self i B) n) (valid _ (level hi) _))
    (fun i hi => cost _ (level hi) _) (fun a j hj => by simp [val,hj]) (by
      intro a i hi w _ agree
      simp only [val,Nat.not_lt_of_ge (Nat.le_add_right n i),if_false,Nat.add_sub_cancel_left]
      cases hh : i/B with
      | zero =>
        apply init; intro j hj
        simpa [val,hj] using agree j (by omega)
      | succ h =>
        apply next a h (by have := level hi; omega)
        intro l
        have hrow : (h+1)*B ≤ i := by simpa [hh] using Nat.div_mul_le_self i B
        have lt : n+h*B+l.val<n+i := by rw [Nat.succ_mul] at hrow; omega
        have eq : n+h*B+l.val = n+(h*B+l.val) := Nat.add_assoc _ _ _
        simpa [val,eq,(splitIndex h l).1,(splitIndex h l).2] using agree _ lt)
    _ outlt
  refine ⟨C,size,fun a => ?_⟩
  simpa [val,Nat.add_assoc,(splitIndex rounds out).1,(splitIndex rounds out).2] using ev a

end MixedORAM.PublicRead.CrossingCircuit
end

/- CrossingPadding -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

def anyWire (start : ℕ) : ℕ → Expr
  | 0 => .lit false
  | k+1 => .disj (anyWire start k) (.wire (start+k))

theorem any_cost (start k : ℕ) : (anyWire start k).cost=2*k+1 := by
  induction k <;> simp [anyWire,Expr.cost, *] <;> omega

theorem any_valid (start k n : ℕ) (h : start+k ≤ n) : (anyWire start k).Valid n := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨ih (by omega),by change start+k < n; omega⟩

theorem any_eval (start k : ℕ) (v : List Bool) : (anyWire start k).eval v=true ↔
    ∃ i, start ≤ i ∧ i < start+k ∧ v.getD i false=true := by
  induction k with
  | zero => simp [anyWire,Expr.eval]; omega
  | succ k ih =>
    simp only [anyWire,Expr.eval,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,ge,lt,bit⟩|bit)
      · exact ⟨i,ge,by omega,bit⟩
      · exact ⟨start+k,by omega,by omega,bit⟩
    · rintro ⟨i,ge,lt,bit⟩; by_cases l : i < start+k
      · exact Or.inl ⟨i,ge,l,bit⟩
      · obtain rfl : i=start+k := by omega
        exact Or.inr bit

/-- On a padded string with room for the final one, there is a set bit
strictly after offset i exactly when i is part of the original string. -/
theorem later_bit_iff (s : List Bool) (n i : ℕ) (room : s.length < n) :
    (∃ j, i < j ∧ j < n ∧ (LaconicBarrier.padIn n s).getD j false=true) ↔ i < s.length := by
  constructor
  · rintro ⟨j,hj,jn,bit⟩
    by_contra! hi
    have gt : s.length < j := by omega
    unfold LaconicBarrier.padIn at bit
    rw [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt jn,List.getElem?_append_right gt.le] at bit
    cases eq : j-s.length with
    | zero => omega
    | succ k => simp [eq,List.getElem?_replicate,show k<n by omega] at bit
  · intro hi; refine ⟨s.length,hi,room,?_⟩
    simp [LaconicBarrier.padIn,List.getD_eq_getElem?_getD,List.getElem?_take_of_lt room]

/-- A linear gate bound suffices to exclude all offsets in the padding.
Offset j is relative to the payload after the advice and overflow bits. -/
theorem payload_guard_circuit (n j : ℕ) (h : j+3 ≤ n) :
    ∃ C : Circuit n, C.gates.length ≤ 2*n+2 ∧ ∀ s : List Bool, s.length+2 < n →
      (C.eval (LaconicBarrier.padIn n ([false,false]++s))=true ↔ j < s.length) := by
  let first := j+3
  let p := anyWire first (n-first)
  have valid : p.Valid n := any_valid _ _ _ (by dsimp [first]; omega)
  obtain ⟨C,size,ev⟩ := compile_rows n [p] (by
    intro i hi
    have : i=0 := by simpa using hi
    subst i; exact valid) n (by simp)
  refine ⟨C,by rw [size]; simp only [p,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.add_zero,any_cost]; omega,?_⟩
  intro s room
  let text := [false,false]++s
  let bits := LaconicBarrier.padIn n text
  have len : bits.length=n := by simp [bits,LaconicBarrier.padIn]; omega
  rw [ev bits len]
  change (bits++[p.eval bits]).getD n false=true ↔ _
  rw [← len,List.getD_eq_getElem?_getD,List.getElem?_concat_length]
  change (anyWire first (n-first)).eval bits=true ↔ _
  rw [any_eval,show first+(n-first)=n by dsimp [first]; omega]
  have eq := later_bit_iff text n (j+2) (by simp [text]; omega)
  have length : text.length=2+s.length := by simp [text]; omega
  constructor
  · rintro ⟨i,hi,lt,bit⟩
    have bound := eq.mp ⟨i,by change j+3 ≤ i at hi; omega,lt,bit⟩
    omega
  · intro lt
    obtain ⟨i,hi,hn,bit⟩ := eq.mpr (by omega)
    exact ⟨i,by dsimp [first]; omega,hn,bit⟩

end MixedORAM.PublicRead.CrossingCircuit
end

/- CutoffInputCell -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

private def live (n i : ℕ) := anyWire (min n (i+1)) (n-min n (i+1))

private theorem live_spec (n i : ℕ) :
    (live n i).Valid n ∧ (live n i).cost ≤ 2*n+1 ∧
    ∀ s : List Bool, s.length<n →
    ((live n i).eval (LaconicBarrier.padIn n s)=true ↔ i<s.length) := by
  refine ⟨any_valid _ _ _ (by omega), by unfold live; rw [any_cost]; omega, ?_⟩
  intro s hs
  rw [live,any_eval,← later_bit_iff s n i hs]
  constructor <;> rintro ⟨j,hj,hn,b⟩ <;> exact ⟨j,by omega,by omega,b⟩

private def dataCell (n i : ℕ) (sym : Option (Option Bool)) : Expr :=
  match sym with
  | none => .neg (live n i)
  | some none => .lit false
  | some (some b) =>
    let w : Expr := if i<n then .wire i else .lit false
    .conj (live n i) (if b then w else .neg w)

private theorem cell_bounds (n i : ℕ) (sym : Option (Option Bool)) :
    (dataCell n i sym).Valid n ∧ (dataCell n i sym).cost ≤ 2*n+4 := by
  have ⟨hv,hc,_⟩ := live_spec n i
  cases sym with
  | none => exact ⟨hv, by change (live n i).cost+1 ≤ _; omega⟩
  | some s =>
    cases s with
    | none => exact ⟨trivial, by change 1 ≤ _; omega⟩
    | some b =>
      cases b <;> by_cases hi : i<n <;> simp [dataCell,hi,Expr.Valid,Expr.cost,hv] <;> omega

private theorem cell_eval (n i : ℕ) (sym : Option (Option Bool)) (s : List Bool) (hs : s.length<n) :
    (dataCell n i sym).eval (LaconicBarrier.padIn n s) =
      decide ((s.map some)[i]? = sym) := by
  have h := (live_spec n i).2.2 s hs
  by_cases hi : i<s.length
  · have hn : i<n := by omega
    have wire : (LaconicBarrier.padIn n s).getD i false = s[i] := by
      simp [LaconicBarrier.padIn,List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hn,
        List.getElem?_append_left hi,hi]
    rw [List.getD_eq_getElem?_getD] at wire
    have hl := h.mpr hi
    cases sym with
    | none => simp [dataCell,Expr.eval,hl,List.getElem?_map,hi]
    | some val =>
      cases val with
      | none => simp [dataCell,Expr.eval,List.getElem?_map,hi]
      | some b =>
        cases b <;> cases hb : s[i] <;> simp [dataCell,Expr.eval,hl,hn,wire,hi,List.getElem?_map,hb]
  · have hl : (live n i).eval (LaconicBarrier.padIn n s)=false := by
      cases hh : (live n i).eval (LaconicBarrier.padIn n s) <;> simp_all
    have hn : s[i]?=none := List.getElem?_eq_none (by omega)
    cases sym with
    | none => simp [dataCell,Expr.eval,hl,List.getElem?_map,hn]
    | some val =>
      cases val <;> simp [dataCell,Expr.eval,hl,List.getElem?_map,hn]

private def selectEnd (branch : ℕ → Expr) (start : ℕ) : ℕ → Expr
  | 0 => .lit false
  | k+1 => .disj (.conj (.neg (.wire start)) (branch start))
      (.conj (.wire start) (selectEnd branch (start+2) k))

private theorem select_bounds (n limit : ℕ) (f : ℕ → Expr)
    (hf : ∀ i, (f i).Valid n ∧ (f i).cost ≤ limit) (start k : ℕ) (fit : start+2*k ≤ n) :
    (selectEnd f start k).Valid n ∧ (selectEnd f start k).cost ≤ k*(limit+6)+1 := by
  induction k generalizing start with
  | zero => exact ⟨trivial,by simp [selectEnd,Expr.cost]⟩
  | succ k ih =>
    obtain ⟨hv,hc⟩ := ih (start+2) (by omega)
    have hh := (hf start).2
    exact ⟨⟨⟨by change start<n; omega,(hf start).1⟩,by change start<n; omega,hv⟩,
      by simp only [selectEnd,Expr.cost,Nat.succ_mul]; omega⟩

private theorem select_eval (f : ℕ → Expr) (z : List Bool) (v : List Bool) (k start : ℕ)
    (hk : z.length < k) (agree : ∀ i < (encStr z).length,
      v.getD (start+i) false = (encStr z).getD i false) :
    (selectEnd f start k).eval v = (f (start+2*z.length)).eval v := by
  induction z generalizing start k with
  | nil =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have h := agree 0 (by simp [encStr])
      simp [encStr] at h
      simp [selectEnd,Expr.eval,h]
  | cons b zs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have h := agree 0 (by simp [encStr])
      simp [encStr] at h
      have step := ih k (start+2) (by simpa using hk) (by
        intro i hi
        have hh := agree (i+2) (by simp [encStr] at hi ⊢; omega)
        simpa [encStr,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.getD_eq_getElem?_getD] using hh)
      have tag : v.getD start false = true := by simpa [List.getD_eq_getElem?_getD] using h
      have pos : start+2*(b::zs).length = start+2+2*zs.length := by simp; omega
      simp only [selectEnd,Expr.eval,tag,Bool.not_true,Bool.false_and,Bool.true_and,Bool.false_or,step,pos]


private theorem encoded_size (z : List Bool) : (encStr z).length=2*z.length+1 := by
  induction z with
  | nil => rfl
  | cons b zs ih => change (encStr zs).length+1+1=2*(zs.length+1)+1; omega

/-- Position i in the tuple after inserting the separator at boundary L.
Subsequent data are shifted one place. -/
private def afterHeader (n i L : ℕ) (sym : Option (Option Bool)) : Expr :=
  if i=L then .lit (decide (some none = sym)) else dataCell n (if i<L then i else i-1) sym

private theorem inserted_cell (n i : ℕ) (u v : List Bool) (sym : Option (Option Bool))
    (room : (u++v).length < n) :
    (afterHeader n i u.length sym).eval (LaconicBarrier.padIn n (u++v)) =
      decide (((u.map some ++ none :: v.map some)[i]?) = sym) := by
  by_cases he : i=u.length
  · subst i; simp [afterHeader,Expr.eval,List.getElem?_append_right]
  by_cases hl : i<u.length
  · simp [afterHeader,he,hl,cell_eval _ _ _ _ room,List.map_append,
      List.getElem?_append_left (show i<(u.map some).length by simpa)]
  · have h : u.length < i := by omega
    simp only [afterHeader,if_neg he,if_neg hl,cell_eval _ _ _ _ room,List.map_append]
    rw [List.getElem?_append_right (by simp; omega : (u.map some).length ≤ i-1),
      List.getElem?_append_right (by simp; omega : (u.map some).length ≤ i)]
    simp only [List.length_map]
    have sub : i-u.length = (i-1-u.length)+1 := by omega
    rw [sub,List.getElem?_cons_succ]

private def tapeBranch (n κ i endTag : ℕ) (sym : Option (Option Bool)) : Expr :=
  if i<κ then .lit (decide (some (some true) = sym))
  else if i=κ then .lit (decide (some none = sym))
  else afterHeader n (i-(κ+1)) (endTag+1) sym

private theorem branch_bounds (n κ i t : ℕ) (sym : Option (Option Bool)) :
    (tapeBranch n κ i t sym).Valid n ∧ (tapeBranch n κ i t sym).cost ≤ 2*n+4 := by
  unfold tapeBranch afterHeader
  repeat' split
  all_goals first | exact cell_bounds _ _ _ | exact ⟨trivial,by change 1 ≤ _; omega⟩

private theorem branch_eval (n κ i : ℕ) (z payload : List Bool) (sym : Option (Option Bool))
    (room : (encStr z++payload).length<n) :
    (tapeBranch n κ i (2*z.length) sym).eval (LaconicBarrier.padIn n (encStr z++payload)) =
      decide ((tupleEnc [LaconicBarrier.unary κ,encStr z,payload])[i]? = sym) := by
  have tup : tupleEnc [LaconicBarrier.unary κ,encStr z,payload] =
    List.replicate κ (some true) ++ none :: ((encStr z).map some ++ none :: payload.map some) := by
    simp [tupleEnc,List.intercalate,LaconicBarrier.unary]
  rw [tup]
  by_cases hl : i<κ
  · simp [tapeBranch,hl,Expr.eval,List.getElem?_append_left (by simpa : i<(List.replicate κ (some true)).length),
      List.getElem?_replicate]
  by_cases he : i=κ
  · subst i; simp [tapeBranch,Expr.eval,List.getElem?_append_right]
  have kj : κ+1 ≤ i := by omega
  simp only [tapeBranch,if_neg hl,if_neg he,←encoded_size z]
  rw [List.getElem?_append_right (by simp; omega : (List.replicate κ (some true)).length ≤ i)]
  simp only [List.length_replicate]
  rw [show i-κ = (i-(κ+1))+1 by omega,List.getElem?_cons_succ]
  exact inserted_cell n _ (encStr z) payload sym room

theorem cutoff_tuple_cell_expr (n κ i : ℕ) (sym : Option (Option Bool)) :
    ∃ p : Expr, p.Valid n ∧ p.cost ≤ (n/2)*(2*n+10)+1 ∧
      ∀ (z payload : List Bool), (encStr z++payload).length<n →
        p.eval (LaconicBarrier.padIn n (encStr z++payload)) =
          decide ((tupleEnc [LaconicBarrier.unary κ,encStr z,payload])[i]? = sym) := by
  let f := fun t => tapeBranch n κ i t sym
  let p := selectEnd f 0 (n/2)
  obtain ⟨valid,cost⟩ := select_bounds n (2*n+4) f (fun t => branch_bounds _ _ _ t _) 0 (n/2) (by omega)
  refine ⟨p,valid,cost,?_⟩
  intro z payload room
  let raw := encStr z++payload
  let v := LaconicBarrier.padIn n raw
  have hk : z.length<n/2 := by simp only [List.length_append,encoded_size] at room; omega
  have boundary := select_eval f z v (n/2) 0 hk (by
    intro j hj
    have hr : j<raw.length := by simp [raw]; omega
    have hn : j<n := hr.trans room
    simp [v,raw,LaconicBarrier.padIn,List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hn,
      List.getElem?_append_left hr,List.getElem?_append_left hj])
  exact boundary.trans (by simpa [f,v,raw] using branch_eval n κ i z payload sym room)

/-- Each initial tape cell of the event machine can be decoded from the
mission's padded distinguisher input. The symbol test includes separators
and implicit blanks. The size bound is independent of the cell position. -/
theorem cutoff_tuple_cell_circuit (n κ i : ℕ) (sym : Option (Option Bool)) :
    ∃ C : Circuit n, C.gates.length ≤ (n/2)*(2*n+10)+2 ∧
      ∀ (z payload : List Bool), (encStr z++payload).length<n →
        C.eval (LaconicBarrier.padIn n (encStr z++payload)) =
          decide ((tupleEnc [LaconicBarrier.unary κ,encStr z,payload])[i]? = sym) := by
  obtain ⟨p,valid,cost,sem⟩ := cutoff_tuple_cell_expr n κ i sym
  obtain ⟨C,size,ev⟩ := compile_rows n [p] (by
    intro j hj
    obtain rfl : j=0 := by simpa using hj
    exact valid) n (by simp)
  refine ⟨C,?_,?_⟩
  · rw [size]; change p.cost+0+1 ≤ _
    omega
  · intro z payload room
    let raw := encStr z++payload
    let v := LaconicBarrier.padIn n raw
    have len : v.length=n := by simp [v,LaconicBarrier.padIn]; omega
    have eval : C.eval v=p.eval v := by
      rw [ev v len]
      change (v++[p.eval v]).getD n false=p.eval v
      rw [←len,List.getD_eq_getElem?_getD,List.getElem?_concat_length]; rfl
    rw [eval]
    exact sem z payload room

end MixedORAM.PublicRead.CrossingCircuit
end

/- CutoffMachineSimulation -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.MachineCircuit
open KarpLiptonOM MixedORAM.PublicRead.CrossingCircuit

private abbrev Slots (M : OracleTM) (T : ℕ) :=
  M.Q ⊕ Bool × (Unit ⊕ Bool × Fin T) × Option M.Γ

private def slotTest {M : OracleTM} {T : ℕ} : Slots M T → Test M
  | .inl q => .state q
  | .inr (b,.inl _,s) => .cell b .head s
  | .inr (b,.inr (false,i),s) => .cell b (.left i.val) s
  | .inr (b,.inr (true,i),s) => .cell b (.right i.val) s

private theorem slot_surj {M : OracleTM} {T : ℕ} (x : Test M) (hr : x.radius≤T) :
    ∃ s : Slots M T, slotTest s=x := by
  cases x with
  | state q => exact ⟨.inl q,rfl⟩
  | cell b p s =>
    cases p with
    | head => exact ⟨.inr (b,.inl (),s),rfl⟩
    | left i =>
      change i+1≤T at hr
      exact ⟨.inr (b,.inr (false,⟨i,by omega⟩),s),rfl⟩
    | right i =>
      change i+1≤T at hr
      exact ⟨.inr (b,.inr (true,⟨i,by omega⟩),s),rfl⟩

private theorem initial_row (M : OracleTM) (n κ : ℕ) (t : Test M) :
    ∃ e : Expr, e.Valid n ∧ e.cost≤(n/2)*(2*n+10)+1 ∧
      ∀ (z data : List Bool), (encStr z++data).length<n →
        e.eval (LaconicBarrier.padIn n (encStr z++data)) =
          t.read (M.init (tupleEnc [LaconicBarrier.unary κ,encStr z,data])) := by
  classical
  let f : Option (Option Bool) → Option M.Γ := Option.map M.ι
  have atCell (i : ℕ) (s : Option M.Γ) :
      ∃ e : Expr, e.Valid n ∧ e.cost≤(n/2)*(2*n+10)+1 ∧
        ∀ (z data : List Bool), (encStr z++data).length<n →
          e.eval (LaconicBarrier.padIn n (encStr z++data)) =
          decide (f ((tupleEnc [LaconicBarrier.unary κ,encStr z,data])[i]?)=s) := by
    by_cases ht : ∃ a, f a=s
    · obtain ⟨a,rfl⟩ := ht
      obtain ⟨e,valid,cost,ev⟩ := cutoff_tuple_cell_expr n κ i a
      refine ⟨e,valid,cost,fun z data room => ?_⟩
      rw [ev z data room]; congr 1
      exact propext (Option.map_injective M.ι.injective).eq_iff.symm
    · refine ⟨.lit false,trivial,by change 1≤_; omega,fun z data _ => ?_⟩
      change false=decide _
      simp [fun a => show f a≠s from fun h => ht ⟨a,h⟩]
  cases t with
  | state q => exact ⟨.lit (decide (M.q₀=q)),trivial,by change 1≤_; omega,fun _ _ _ => rfl⟩
  | cell b p s =>
    cases b with
    | true =>
      refine ⟨.lit (decide (none=s)),trivial,by change 1≤_; omega,fun _ _ _ => ?_⟩
      cases p <;> rfl
    | false =>
      cases p with
      | left i => exact ⟨.lit (decide (none=s)),trivial,by change 1≤_; omega,fun _ _ _ => rfl⟩
      | head =>
        obtain ⟨e,h,k,ev⟩ := atCell 0 s
        refine ⟨e,h,k,fun z data room => ?_⟩
        rw [ev z data room]; unfold Test.read OracleTM.init Position.read
        cases tupleEnc [LaconicBarrier.unary κ,encStr z,data] <;> rfl
      | right i =>
        obtain ⟨e,h,k,ev⟩ := atCell (i+1) s
        refine ⟨e,h,k,fun z data room => ?_⟩
        rw [ev z data room]; unfold Test.read OracleTM.init Position.read
        cases tupleEnc [LaconicBarrier.unary κ,encStr z,data] with
        | nil => simp [f]
        | cons a xs => simp [f,List.getElem?_map]; cases xs[i]? <;> rfl

private theorem stable_eval (e : Expr) (n : ℕ) (he : e.Valid n) (w v : List Bool)
    (h : ∀ i<n, w.getD i false=v.getD i false) : e.eval w=e.eval v := by
  induction e with
  | lit => rfl
  | wire i => exact h i he
  | neg p ih => simp only [Expr.eval,ih he]
  | conj p q ih jh | disj p q ih jh => simp only [Expr.eval,ih he.1,jh he.2]

def machineWidth (M : OracleTM) (T : ℕ) :=
  Fintype.card M.Q + 2*(1+2*T)*(Fintype.card M.Γ+1)

def machineSize (M : OracleTM) (n T : ℕ) :=
  (T+1)*machineWidth M T*((n/2)*(2*n+10)+1+8*Fintype.card (Control M)+1)+1

/-- A clocked empty-oracle machine's output-head test is a polynomial-size
circuit on the original padded distinguisher input. -/
theorem clocked_event_circuit (M : OracleTM) (κ n T : ℕ) :
    ∃ C : Circuit n, C.gates.length ≤ machineSize M n T ∧
      ∀ z data : List Bool, (encStr z++data).length<n →
        C.eval (LaconicBarrier.padIn n (encStr z++data)) =
          decide ((M.run ∅ T (M.init (tupleEnc [LaconicBarrier.unary κ,encStr z,data]))).work.head =
            some (M.ι (some true))) := by
  classical
  let B := Fintype.card (Slots M T)
  have width : B=machineWidth M T := by simp [B,Slots,machineWidth,Nat.add_comm,Nat.mul_assoc]
  let enc := Fintype.equivFin (Slots M T)
  let test := fun j : Fin B => slotTest (enc.symm j)
  let ix := fun x : Test M => if h : x.radius≤T then enc (Classical.choose (slot_surj x h))
      else enc (.inl M.q₀)
  have ix_ok (x : Test M) (hx : x.radius≤T) : test (ix x)=x := by
    simp [test,ix,hx,Classical.choose_spec (slot_surj x hx)]
  let α := {a : List Bool × List Bool // (encStr a.1++a.2).length<n}
  let input := fun a : α => LaconicBarrier.padIn n (encStr a.val.1++a.val.2)
  let cfg := fun (a : α) h => M.run ∅ h (M.init (tupleEnc [LaconicBarrier.unary κ,encStr a.val.1,a.val.2]))
  let state := fun (a : α) h (j : Fin B) => if (test j).radius≤T-h then (test j).read (cfg a h) else false
  let lim := (n/2)*(2*n+10)+1+8*Fintype.card (Control M)+1
  have rows (h : ℕ) (j : Fin B) : ∃ e : Expr, e.Valid (n+h*B) ∧ e.cost≤lim ∧
      ∀ a : α, ∀ w : List Bool, h≤T →
        (if h=0 then ∀ i<n, w.getD i false=(input a).getD i false
         else ∀ l : Fin B, w.getD (n+(h-1)*B+l.val) false=state a (h-1) l) →
        e.eval w=state a h j := by
    by_cases keep : (test j).radius≤T-h
    · cases h with
      | zero =>
        obtain ⟨p,valid,cost,sem⟩ := initial_row M n κ (test j)
        refine ⟨p,by simpa using valid, by dsimp [lim]; omega,?_⟩
        intro a w ht agree
        have eq := stable_eval p n valid w (input a) (by simpa using agree)
        rw [eq]; simp only [Nat.sub_zero] at keep; simpa [input,state,keep,cfg,OracleTM.run] using sem a.val.1 a.val.2 a.property
      | succ h =>
        by_cases active : h<T
        · let wire := fun x => n+h*B+(ix x).val
          obtain ⟨p,pv,pc,sem⟩ := machine_step_row M (test j) (n+(h+1)*B) wire (by
            intro x _; dsimp [wire]; rw [Nat.succ_mul]; have := (ix x).isLt; omega)
          refine ⟨p,pv,by dsimp [lim]; omega,?_⟩
          intro a w ht agree
          have prev : ∀ l : Fin B, w.getD (n+h*B+l.val) false=state a h l := by simpa using agree
          have runEq : cfg a (h+1)=M.step ∅ (cfg a h) := by
            simp [cfg,OracleTM.run,Function.iterate_succ_apply']
          change p.eval w = (if (test j).radius ≤ T-(h+1) then (test j).read (cfg a (h+1)) else false)
          rw [if_pos keep,runEq]
          apply sem
          intro x hx
          have r : x.radius≤T-h := by omega
          simpa [wire,state,ix_ok x (by omega),r] using prev (ix x)
        · -- Rows beyond the chosen clock are unused.
          exact ⟨.lit false,trivial,by change 1≤_; dsimp [lim]; omega,fun _ _ ht => False.elim (by omega)⟩
    · refine ⟨.lit false,trivial,by change 1≤_; dsimp [lim]; omega,?_⟩
      intro a w _ _; simp [Expr.eval,state,keep]
  let target : Test M := .cell false .head (some (M.ι (some true)))
  have rt : target.radius=0 := rfl
  choose row valid cost sem using rows
  have nonempty : Nonempty (Slots M T) := ⟨.inl M.q₀⟩
  have pos : 0<B := Fintype.card_pos_iff.mpr nonempty
  obtain ⟨C,size,ev⟩ := compile_clock_layers n B T lim pos input (by intro a; simp [input,LaconicBarrier.padIn]; omega)
    state row (fun h _ j => valid h j) (fun h _ j => cost h j)
    (fun a j w ag => sem 0 j a w (Nat.zero_le _) (by simpa using ag))
    (fun a h ht j w ag => sem (h+1) j a w (by omega) (by simpa using ag)) (ix target)
  refine ⟨C,by simpa [machineSize,width,lim] using size,?_⟩
  intro z data room
  have eq := ev (⟨(z,data),room⟩ : α)
  simpa [state,ix_ok target (by omega),rt,input,cfg,target,Test.read,Position.read] using eq

end MixedORAM.PublicRead.MachineCircuit
end

/- CutoffOverflowCircuit -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

/-- Each pair consists of a tag and a data wire. A zero tag ends the
auxiliary code, so its data wire is the overflow flag. -/
def firstFlag (start : ℕ) : ℕ → Expr
  | 0 => .lit false
  | k+1 =>
    .disj (.conj (.neg (.wire start)) (.wire (start+1)))
      (.conj (.wire start) (firstFlag (start+2) k))

private theorem flag_valid (start k n : ℕ) (h : start+2*k ≤ n) :
    (firstFlag start k).Valid n := by
  induction k generalizing start with
  | zero => trivial
  | succ k ih =>
    exact ⟨⟨by change start<n; omega, by change start+1<n; omega⟩,
      by change start<n; omega, ih (start+2) (by omega)⟩

private theorem flag_cost (start k : ℕ) : (firstFlag start k).cost = 7*k+1 := by
  induction k generalizing start <;> simp [firstFlag,Expr.cost, *] <;> omega

private theorem flag_eval (z : List Bool) (flag : Bool) (k start : ℕ) (v : List Bool)
    (hk : z.length < k)
    (agrees : ∀ i < (encStr z ++ [flag]).length,
      v.getD (start+i) false = (encStr z ++ [flag]).getD i false) :
    (firstFlag start k).eval v = flag := by
  induction z generalizing start k with
  | nil =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have h0 := agrees 0 (by simp [encStr])
      have h1 := agrees 1 (by simp [encStr])
      simp [encStr] at h0 h1
      simp [firstFlag,Expr.eval,h0,h1]
  | cons b zs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have h0 := agrees 0 (by simp [encStr])
      simp [encStr] at h0
      have restFlag := ih k (start+2) (by simpa using hk) (by
        intro i hi
        have h := agrees (i+2) (by simp [encStr] at hi ⊢; omega)
        simpa [encStr,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.getD_eq_getElem?_getD]
          using h)
      simp [firstFlag,Expr.eval,h0,restFlag]

private theorem aux_length (z : List Bool) : (encStr z).length = 2*z.length+1 := by
  induction z with
  | nil => rfl
  | cons b zs ih =>
    change (encStr zs).length+1+1 = 2*(zs.length+1)+1
    omega

/-- A single circuit for a given input width reads the overflow flag after
arbitrary self-delimiting auxiliary information, for every padded payload. -/
theorem cutoff_overflow_circuit (n : ℕ) :
    ∃ C : Circuit n, C.gates.length ≤ 7*(n/2)+2 ∧
      ∀ (z : List Bool) (flag : Bool) (tail : List Bool),
        (encStr z ++ flag :: tail).length < n →
        C.eval (LaconicBarrier.padIn n (encStr z ++ flag :: tail)) = flag := by
  let p := firstFlag 0 (n/2)
  have valid : p.Valid n := flag_valid _ _ _ (by omega)
  obtain ⟨C,size,ev⟩ := compile_rows n [p] (by
    intro i hi
    obtain rfl : i=0 := by simpa using hi
    exact valid) n (by simp)
  refine ⟨C,by simp [size,p,flag_cost],?_⟩
  intro z flag tail room
  let raw := encStr z ++ flag :: tail
  let v := LaconicBarrier.padIn n raw
  have len : v.length=n := by simp [v,LaconicBarrier.padIn]; omega
  have eval : C.eval v=p.eval v := by
    rw [ev v len]
    change (v++[p.eval v]).getD n false = p.eval v
    rw [←len,List.getD_eq_getElem?_getD,List.getElem?_concat_length]
    rfl
  rw [eval]
  apply flag_eval z flag (n/2) 0 v
  · simp only [List.length_append,List.length_cons,aux_length] at room
    omega
  · intro i hi
    have hin : i<n := by simp at hi room; omega
    have eq : raw=(encStr z++[flag])++tail := by simp [raw]
    have hiRaw : i<raw.length := by rw [eq,List.length_append]; omega
    simp only [Nat.zero_add,v,LaconicBarrier.padIn,List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hin,List.getElem?_append_left hiRaw]
    rw [eq,List.getElem?_append_left hi]

end MixedORAM.PublicRead.CrossingCircuit
end

/- MixedCutoffLength -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead
private theorem from_length {n w m a} (I : Impl n w m a) (u : List (Request n w))
    (s : Memory a w × ClientState m w) (xs : List (StepRecord a w)) (h : xs ∈ (I.runFrom u s).support) :
    xs.length = u.length := by
  induction u generalizing s xs with
  | nil =>
    have : xs = [] := by simpa [Impl.runFrom] using h
    simp [this]
  | cons r rs ih =>
    rcases s with ⟨M,s⟩
    simp only [Impl.runFrom,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at h
    obtain ⟨_,_,t,ht,rfl⟩ := h
    simp [ih _ t ht]

theorem cutoff_trace_request_count {n w m a} (I : Impl n w m a) (A₀ : Fin n → BitVec w)
    (u : List (Request n w)) (tr : Trace a) (h : tr ∈ (I.traceDist A₀ u).support) :
    tr.2.length = u.length := by
  simp only [Impl.traceDist,Impl.run,PMF.mem_support_map_iff,PMF.mem_support_bind_iff] at h
  obtain ⟨_,⟨_,_,xs,hx,rfl⟩,rfl⟩ := h
  simpa [traceOf] using from_length I u _ xs hx

private theorem encoded_prefix {a : ℕ} (s : List (Option (Probe a))) (b : ℕ) :
    ((upToProbes b s).flatMap encSym).length ≤ (a+2)*b + (s.filter Option.isNone).length := by
  induction s generalizing b with
  | nil => simp [upToProbes]
  | cons x xs ih =>
    cases b with
    | zero => simp [upToProbes]
    | succ b =>
      cases x with
      | none => have h := ih (b+1); simp [upToProbes,encSym] at h ⊢; omega
      | some q =>
        have h := ih b
        simp [upToProbes,encSym,List.filter_cons,Nat.mul_succ] at *; omega

private theorem encoded_full {a : ℕ} (s : List (Option (Probe a))) :
    (s.flatMap encSym).length = (a+2)*symProbes s + (s.filter Option.isNone).length := by
  induction s with
  | nil => simp [symProbes]
  | cons x xs ih =>
    cases x <;> simp [symProbes,List.filter_cons,encSym,Nat.mul_succ] at * <;> omega

private theorem none_count {a : ℕ} (tr : Trace a) :
    ((flatTrace tr).filter Option.isNone).length = tr.2.length+1 := by
  have zero (s : List (Probe a)) : (s.map some).filter Option.isNone = [] := by
    induction s with | nil => rfl | cons x xs ih => simp [List.filter_cons,ih]
  rcases tr with ⟨p,xs⟩
  have rest : ((xs.flatMap (fun ps => ps.map some ++ [none])).filter Option.isNone).length = xs.length := by
    induction xs with | nil => rfl | cons s xs ih => simp [List.filter_append,zero,ih]
  simp [flatTrace,List.filter_append,zero,rest]

theorem encoded_flat_length {a : ℕ} (tr : Trace a) :
    ((flatTrace tr).flatMap encSym).length=(a+2)*symProbes (flatTrace tr)+(tr.2.length+1) := by
  rw [encoded_full,none_count]

private theorem req_length {n w : ℕ} (u : List (Request n w)) : u.length ≤ (encReqs u).length := by
  have H : u.length ≤ (u.flatMap encReq).length := by
    induction u with | nil => simp | cons r rs ih => simp [encReq]; omega
  simpa only [encReqs,List.length_append] using H.trans (Nat.le_add_left _ _)

theorem cutoff_input_length {k : LeakKind} {π : ℕ → Params} (S : Sampler π) (hs : S.Valid k)
    (κ : ℕ) (ρ : Fin (S.coins κ) → Bool) (j : Bool) (I : Impl (π κ).n (π κ).w (π κ).m (π κ).a)
    (tr : Trace (π κ).a) (ht : tr ∈ (I.traceDist (S.gen κ ρ).A₀
        (if j then (S.gen κ ρ).u₁ else (S.gen κ ρ).u₀)).support) (b : ℕ) :
    (encStr (S.gen κ ρ).z ++ encTrunc (truncTrace b (flatTrace tr))).length ≤
      (S.circ κ).size + ((π κ).a+2)*b + 2 := by
  have hlen := cutoff_trace_request_count I _ _ tr ht
  have H := congrArg List.length (hs.2 κ ρ).1
  simp [InputPair.enc,LaconicBarrier.MCircuit.eval] at H
  have hbase : (encStr (S.gen κ ρ).z).length + tr.2.length ≤ (S.circ κ).size := by
    have h0 := req_length (S.gen κ ρ).u₀
    have h1 := req_length (S.gen κ ρ).u₁
    unfold LaconicBarrier.MCircuit.size
    cases j <;> simp at hlen <;> omega
  unfold truncTrace; split
  · rename_i h
    have mul := Nat.mul_le_mul_left ((π κ).a+2) h
    simp only [encTrunc,List.length_append,List.length_cons,encoded_full,none_count]; omega
  · have h := encoded_prefix (flatTrace tr) b
    rw [none_count] at h
    simp only [encTrunc,List.length_append,List.length_cons]; omega

/-- One wire budget works for every supported trace, even when its full
untruncated length has no deterministic bound. -/
theorem cutoff_input_poly {k : LeakKind} {π : ℕ → Params} {d : ℕ}
    (hπ : ∀ κ, (π κ).Within d κ) (S : Sampler π) (hs : S.Valid k) (c : ℕ) :
    ∃ e : ℕ, ∀ κ (ρ : Fin (S.coins κ) → Bool) (j : Bool)
      (I : Impl (π κ).n (π κ).w (π κ).m (π κ).a) (tr : Trace (π κ).a),
      tr ∈ (I.traceDist (S.gen κ ρ).A₀ (if j then (S.gen κ ρ).u₁ else (S.gen κ ρ).u₀)).support →
      (encStr (S.gen κ ρ).z ++ encTrunc (truncTrace (64*(κ+2)^c) (flatTrace tr))).length + 1 ≤
        (κ+2)^e := by
  obtain ⟨s,hsize⟩ := hs.1
  refine ⟨8 + max s (d+c),?_⟩
  intro κ ρ j I tr ht
  let q := κ+2
  have q2 : 2 ≤ q := by dsimp [q]; omega
  have q1 : 1 ≤ q := by omega
  have h := cutoff_input_length S hs κ ρ j I tr ht (64*q^c)
  have hp := (hπ κ).2.2.2.1
  change (π κ).a ≤ q^d at hp
  have hd : 1 ≤ q^d := Nat.one_le_pow _ _ q1
  have hu : 1 ≤ q^(max s (d+c)) := Nat.one_le_pow _ _ q1
  have hm : q^(d+c) ≤ q^(max s (d+c)) := Nat.pow_le_pow_right q1 (le_max_right _ _)
  have hz : (S.circ κ).size ≤ q^(max s (d+c)) :=
    ((hsize κ).2).trans (Nat.pow_le_pow_right q1 (le_max_left _ _))
  have p : ((π κ).a+2)*(64*q^c) ≤ 192*q^(max s (d+c)) := by
    calc
      _ ≤ (3*q^d)*(64*q^c) := Nat.mul_le_mul_right _ (by omega)
      _ = 192*q^(d+c) := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left 192 hm
  have h256 : 256 ≤ q^8 := Nat.pow_le_pow_left q2 8
  change _ ≤ q^(8+max s (d+c))
  rw [pow_add]
  exact le_trans (by change _ ≤ 256*q^(max s (d+c)); dsimp only [q] at *; omega)
    (Nat.mul_le_mul_right _ h256)
end MixedORAM.PublicRead
end

/- CutoffEventClock -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead
open KarpLiptonOM

private theorem halted_output_at {M : OracleTM} {input : List (List Bool)}
    {out : List Bool} {t T : ℕ} (h : LaconicBarrier.RunsWithin M input out t) (ht : t ≤ T) :
    (M.run ∅ T (M.init (tupleEnc input))).work.bits M.ι = out := by
  obtain ⟨halt, bits⟩ := h
  let v := M.run ∅ t (M.init (tupleEnc input))
  have fixed : M.step ∅ v = v := by
    change v.state = M.qaccept ∨ v.state = M.qreject at halt
    simp [OracleTM.step, halt]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_comm, OracleTM.run, Function.iterate_add_apply]
  exact (congrArg (fun x : M.Cfg => x.work.bits M.ι) (Function.iterate_fixed fixed s)).trans bits

private theorem output_bit_at_head {M : OracleTM} {v : M.Cfg} {b : Bool}
    (h : v.work.bits M.ι = [b]) :
    decide (v.work.head = some (M.ι (some true))) = b := by
  by_cases y : v.work.head = some (M.ι (some true)) ∨
      v.work.head = some (M.ι (some false))
  · simpa [Tape.bits, List.takeWhile_cons, y] using (congrArg List.head? h)
  · simp [Tape.bits, List.takeWhile_cons, y] at h

/-- A single polynomial clock reads every nonoverflowing event in either sampler
branch. Its output wire only needs to test the scanned work symbol. -/
theorem cutoff_event_machine_clock {k : LeakKind} {π : ℕ → Params} {d : ℕ}
    (hπ : ∀ κ, (π κ).Within d κ) (S : Sampler π) (hs : S.Valid k) (c : ℕ)
    (E : (κ : ℕ) → List Bool → Trace (π κ).a → Bool)
    (machine : LaconicBarrier.PolyTimeOn (ι := (κ : ℕ) × List Bool × Trace (π κ).a)
      (fun i => [LaconicBarrier.unary i.1, encStr i.2.1, encTrunc (flatTrace i.2.2, false)])
      (fun i => [E i.1 i.2.1 i.2.2])) :
    ∃ (M : OracleTM) (e : ℕ), ∀ κ (ρ : Fin (S.coins κ) → Bool) (j : Bool)
      (I : Impl (π κ).n (π κ).w (π κ).m (π κ).a) (tr : Trace (π κ).a),
      tr ∈ (I.traceDist (S.gen κ ρ).A₀ (if j then (S.gen κ ρ).u₁ else (S.gen κ ρ).u₀)).support →
      symProbes (flatTrace tr) ≤ 64*(κ+2)^c →
      let z := (S.gen κ ρ).z
      let input := tupleEnc [LaconicBarrier.unary κ, encStr z, encTrunc (flatTrace tr, false)]
      decide ((M.run ∅ ((κ+2)^e) (M.init input)).work.head = some (M.ι (some true))) = E κ z tr := by
  obtain ⟨q, M, hM⟩ := machine
  obtain ⟨u, hu⟩ := cutoff_input_poly hπ S hs c
  refine ⟨M, (max u 1 + 2)*q, ?_⟩
  intro κ ρ j I tr ht hb
  dsimp only
  apply output_bit_at_head
  apply halted_output_at (hM ⟨κ, (S.gen κ ρ).z, tr⟩)
  have h := hu κ ρ j I tr ht
  simp only [truncTrace, if_pos hb, List.length_append] at h
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have base : 1 ≤ κ+2 := by omega
  have h₁ := Nat.pow_le_pow_right base (le_max_left u 1)
  have h₂ := Nat.pow_le_pow_right base (le_max_right u 1)
  rw [pow_one] at h₂
  have four : 4 ≤ (κ+2)^2 := by nlinarith
  rw [pow_add]
  apply le_trans _ (Nat.mul_le_mul_left ((κ+2)^(max u 1)) four)
  simp [tupleEnc, List.intercalate, LaconicBarrier.unary]
  omega

end MixedORAM.PublicRead
end

/- MixedPrivacyTransfer -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead

private theorem pexp_shift {α : Type} (p : PMF α) (f g : α → ENNReal) (δ : ENNReal)
    (h : ∀ x ∈ p.support, f x ≤ g x + δ) : pexp p f ≤ pexp p g + δ := by
  unfold pexp
  calc
    _ ≤ ∑' x, p x * (g x + δ) := by
      apply ENNReal.tsum_le_tsum; intro x
      by_cases hx : x ∈ p.support
      · exact mul_le_mul_of_nonneg_left (h x hx) bot_le
      · simp [(p.apply_eq_zero_iff x).mpr hx]
    _ = _ := by simp_rw [mul_add]; rw [ENNReal.tsum_add,ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

theorem stat_event_transfer (n w m a : ℕ) (k : LeakKind) (I : Impl n w m a) (Nbar : ℕ)
    (δ : ENNReal) (priv : StatPrivate k I Nbar δ) {ζ : Type}
    (σ : PMF ((Fin n → BitVec w) × List (Request n w) × List (Request n w) × ζ))
    (hs : ∀ x ∈ σ.support, Comparable k x.2.1 x.2.2.1 ∧ x.2.1.length ≤ Nbar)
    (E : ζ → Trace a → Prop) :
    pexp σ (fun x => (I.traceDist x.1 x.2.1).toOuterMeasure {tr | E x.2.2.2 tr}) ≤
      pexp σ (fun x => (I.traceDist x.1 x.2.2.1).toOuterMeasure {tr | E x.2.2.2 tr}) + δ := by
  apply pexp_shift; intro x hx
  have h := priv x.1 _ _ (hs x hx).1 (hs x hx).2
  exact tsub_le_iff_left.mp ((le_iSup _ {tr | E x.2.2.2 tr}).trans h)

private theorem count_flat {a w : ℕ} (p : List (Probe a)) (xs : List (StepRecord a w)) :
    symProbes (flatTrace (p,traceOf xs)) = p.length + totalProbes xs := by
  have one (l : List (Probe a)) : ((l.map some).filter Option.isSome).length = l.length := by
    induction l with | nil => rfl | cons x xs ih => simp [List.filter_cons,ih]
  have rest : (((traceOf xs).flatMap (fun ps => ps.map some ++ [none])).filter Option.isSome).length =
      totalProbes xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [traceOf,List.map_cons,List.flatMap_cons,List.filter_append,List.length_append] at *
      simp [totalProbes,one,ih]
  simp [symProbes,flatTrace,List.filter_append,one,rest]

private theorem finite_mass {α : Type} (p : PMF α) (s : Set α) : p.toOuterMeasure s ≠ ⊤ := by
  have h : p.toOuterMeasure s ≤ p.toOuterMeasure Set.univ := p.toOuterMeasure.mono (Set.subset_univ s)
  rw [(p.toOuterMeasure_apply_eq_one_iff _).mpr (Set.subset_univ _)] at h
  exact ne_top_of_le_ne_top ENNReal.one_ne_top h

private def avg {ι α : Type} [Fintype ι] (v : ENNReal) (p : ι → PMF α) (s : ι → Set α) :=
  ∑ i, v * (p i).toOuterMeasure (s i)

private theorem avg_real {ι α : Type} [Fintype ι] (v : ENNReal) (hv : v ≠ ⊤)
    (p : ι → PMF α) (s : ι → Set α) :
    (avg v p s).toReal = ∑ i, v.toReal * ((p i).toOuterMeasure (s i)).toReal := by
  unfold avg
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top hv (finite_mass _ _))]
  simp only [ENNReal.toReal_mul]

private theorem mono_real {α : Type} (p : PMF α) {s t : Set α} (h : s ⊆ t) :
    (p.toOuterMeasure s).toReal ≤ (p.toOuterMeasure t).toReal :=
  ENNReal.toReal_mono (finite_mass _ _) (p.toOuterMeasure.mono h)

theorem full_trace_overflow_bound {n w m a : ℕ} (I : Impl n w m a) (A₀ : Fin n → BitVec w)
    (u : List (Request n w)) (b : ℕ) :
    (I.traceDist A₀ u).toOuterMeasure {tr | b < symProbes (flatTrace tr)} * b ≤
    pexp (I.run A₀ u) (fun x => ((x.1.length + totalProbes x.2 : ℕ) : ENNReal)) := by
  unfold Impl.traceDist pexp
  rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_apply,← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum; intro x
  by_cases h : b < x.1.length + totalProbes x.2
  · rw [Set.indicator_of_mem (show x ∈ _ from by simpa [count_flat] using h)]
    exact mul_le_mul_of_nonneg_left (show (b:ENNReal) ≤ ((x.1.length+totalProbes x.2 : ℕ):ENNReal) by exact_mod_cast h.le) bot_le
  · rw [Set.indicator_of_notMem (show x ∉ _ from by simpa [count_flat] using h),zero_mul]
    exact bot_le

/-- Probability of overflow, averaged over the sampler's coins. -/
private def tail (A : Family) {π : ℕ → Params} (S : Sampler π) (κ b : ℕ) :=
  avg (1 / 2 ^ S.coins κ) (fun ρ => (A κ (π κ)).traceDist (S.gen κ ρ).A₀ (S.gen κ ρ).u₁)
    (fun _ => {tr | b < symProbes (flatTrace tr)})

theorem sampler_overflow_bound (A : Family) {π : ℕ → Params} (S : Sampler π) (κ b : ℕ) :
    tail A S κ b * b ≤ samplerExpProbes A S κ true := by
  unfold tail avg samplerExpProbes
  rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro ρ _
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (full_trace_overflow_bound _ _ _ _) bot_le

/-- On traces with positive probability the circuit computes the event on complete
inputs and accepts every overflow. No behavior on other bit strings is prescribed. -/
def ImplementsCutoff (A : Family) {π : ℕ → Params} (S : Sampler π)
    (E : (κ : ℕ) → List Bool → Trace (π κ).a → Bool) (b : ℕ → ℕ)
    (D : NoisyOWMPC.Distinguisher) : Prop :=
  ∀ κ (ρ : Fin (S.coins κ) → Bool) (j : Bool) tr,
    tr ∈ ((A κ (π κ)).traceDist (S.gen κ ρ).A₀
      (if j then (S.gen κ ρ).u₁ else (S.gen κ ρ).u₀)).support →
    D.acc κ (encStr (S.gen κ ρ).z ++ encTrunc (truncTrace (b κ) (flatTrace tr))) =
      (if symProbes (flatTrace tr) ≤ b κ then E κ (S.gen κ ρ).z tr else true)

private theorem compare_events {A : Family} {π : ℕ → Params} {S : Sampler π}
    {E : (κ : ℕ) → List Bool → Trace (π κ).a → Bool} {b : ℕ → ℕ} {D : NoisyOWMPC.Distinguisher}
    (ok : ImplementsCutoff A S E b D) (κ : ℕ) :
    samplerEventProb A S E κ false ≤ accProb A S D b κ false ∧
    accProb A S D b κ true ≤ samplerEventProb A S E κ true + (tail A S κ (b κ)).toReal := by
  constructor
  · apply Finset.sum_le_sum; intro ρ _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply ENNReal.toReal_mono (finite_mass _ _)
    apply PMF.toOuterMeasure_mono; rintro tr ⟨he,hs⟩
    change _ = true at he ⊢
    rw [ok κ ρ false tr hs,he]; simp
  · unfold samplerEventProb accProb tail
    rw [avg_real _ (by finiteness)]
    simp only [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_pow,ENNReal.toReal_ofNat,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro ρ _
    rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← ENNReal.toReal_add (finite_mass _ _) (finite_mass _ _)]
    apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite_mass _ _,finite_mass _ _⟩)
    refine (PMF.toOuterMeasure_mono _ ?_).trans (MeasureTheory.measure_union_le _ _)
    rintro tr ⟨he,hs⟩
    change _ = true at he
    rw [ok κ ρ true tr hs] at he
    split at he
    · exact Or.inl he
    · exact Or.inr (Nat.lt_of_not_ge ‹¬ _›)

/-- Computational transfer with the circuit construction isolated. The cutoff
uses only the expected cost of the second input. -/
theorem comp_event_transfer_of_circuit {k : LeakKind} {A : Family} (priv : CompPrivate k A)
    {d : ℕ} {π : ℕ → Params} (hπ : ∀ κ, (π κ).Within d κ) {S : Sampler π} (valid : S.Valid k)
    {E : (κ : ℕ) → List Bool → Trace (π κ).a → Bool} (c : ℕ)
    (cost : ∀ κ, samplerExpProbes A S κ true ≤ ((κ+2 : ℕ) : ENNReal)^c)
    (circuit : ∃ D : NoisyOWMPC.Distinguisher, D.IsPoly ∧
      ImplementsCutoff A S E (fun κ => 64 * (κ+2)^c) D) :
    ∃ ν : ℕ → ℝ, NoisyOWMPC.Negligible ν ∧ ∀ κ,
      samplerEventProb A S E κ false - 1/64 - ν κ ≤ samplerEventProb A S E κ true := by
  obtain ⟨D,hD,ok⟩ := circuit
  let b (κ : ℕ) := 64*(κ+2)^c
  have poly : ∃ e : ℕ, ∀ κ, b κ ≤ (κ+2)^e := by
    refine ⟨6+c, fun κ => ?_⟩
    rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 ≤ κ+2) 6)
  refine ⟨_,priv d π hπ S valid b poly D hD,?_⟩
  intro κ
  have bounds := compare_events ok κ
  have hm := (sampler_overflow_bound A S κ (b κ)).trans (cost κ)
  have hr := ENNReal.toReal_mono (by finiteness) hm
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_pow] at hr
  have hpos : 0 < ((κ+2:ℕ):ℝ)^c := by positivity
  have tailBound : (tail A S κ (b κ)).toReal ≤ 1/64 := by
    have eq : ((b κ : ℕ) : ℝ) = 64*((κ+2:ℕ):ℝ)^c := by simp [b]
    rw [eq,← mul_assoc] at hr
    have := (mul_le_mul_iff_left₀ hpos).mp (hr.trans_eq (one_mul _).symm)
    linarith
  have adv := neg_le_abs (accProb A S D b κ true - accProb A S D b κ false)
  change samplerEventProb A S E κ false ≤ accProb A S D b κ false ∧ accProb A S D b κ true ≤ samplerEventProb A S E κ true + (tail A S κ (b κ)).toReal at bounds
  linarith [bounds.1,bounds.2]
end MixedORAM.PublicRead
end

noncomputable section
namespace MixedORAM.PublicRead

/-- The remaining obligation is a compiler for the mission's tuple-encoded
polynomial-time event machine into a padded-input Boolean circuit. -/
def CutoffCircuitCompilation : Prop :=
  ∀ (k : LeakKind) (A : Family) (d : ℕ) (π : ℕ → Params), (∀ κ, (π κ).Within d κ) →
    ∀ S : Sampler π, S.Valid k →
    ∀ E : (κ : ℕ) → List Bool → Trace (π κ).a → Bool,
      LaconicBarrier.PolyTimeOn (ι := (κ : ℕ) × List Bool × Trace (π κ).a)
        (fun i => [LaconicBarrier.unary i.1, encStr i.2.1, encTrunc (flatTrace i.2.2, false)])
        (fun i => [E i.1 i.2.1 i.2.2]) →
      ∀ c : ℕ, ∃ D : NoisyOWMPC.Distinguisher, D.IsPoly ∧
        ImplementsCutoff A S E (fun κ => 64 * (κ+2)^c) D

theorem lemma_A_3_of_circuit_compilation (compile : CutoffCircuitCompilation) :
    (∀ (n w m a : ℕ) (k : LeakKind) (I : Impl n w m a) (Nbar : ℕ) (δ : ENNReal),
      StatPrivate k I Nbar δ →
      ∀ {ζ : Type}
        (σ : PMF ((Fin n → BitVec w) × List (Request n w) × List (Request n w) × ζ)),
        (∀ x ∈ σ.support, Comparable k x.2.1 x.2.2.1 ∧ x.2.1.length ≤ Nbar) →
        ∀ E : ζ → Trace a → Prop,
          pexp σ (fun x => (I.traceDist x.1 x.2.1).toOuterMeasure {tr | E x.2.2.2 tr}) ≤
            pexp σ (fun x => (I.traceDist x.1 x.2.2.1).toOuterMeasure {tr | E x.2.2.2 tr}) + δ) ∧
    (∀ (k : LeakKind) (A : Family), CompPrivate k A →
      ∀ (d : ℕ) (π : ℕ → Params), (∀ κ, (π κ).Within d κ) →
        ∀ S : Sampler π, S.Valid k →
          ∀ E : (κ : ℕ) → List Bool → Trace (π κ).a → Bool,
            LaconicBarrier.PolyTimeOn (ι := (κ : ℕ) × List Bool × Trace (π κ).a)
              (fun i => [LaconicBarrier.unary i.1, encStr i.2.1,
                encTrunc (flatTrace i.2.2, false)])
              (fun i => [E i.1 i.2.1 i.2.2]) →
            (∃ c : ℕ, ∀ κ, samplerExpProbes A S κ true ≤ ((κ + 2 : ℕ) : ENNReal) ^ c) →
            ∃ ν : ℕ → ℝ, NoisyOWMPC.Negligible ν ∧ ∀ κ,
              samplerEventProb A S E κ false - 1 / 64 - ν κ ≤
                samplerEventProb A S E κ true) := by
  refine ⟨fun n w m a k I Nbar δ h => @stat_event_transfer n w m a k I Nbar δ h,?_⟩
  intro k A priv d π hπ S valid E machine hcost
  obtain ⟨c,cost⟩ := hcost
  exact comp_event_transfer_of_circuit priv hπ valid c cost (compile k A d π hπ S valid E machine c)

end MixedORAM.PublicRead

end
end

/- CrossingCircuitEmbedding -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

private def gateRow (base : ℕ) : Gate → Expr
  | .const b => .lit b
  | .not i => .neg (.wire (base+i))
  | .and i j => .conj (.wire (base+i)) (.wire (base+j))
  | .or i j => .disj (.wire (base+i)) (.wire (base+j))

private def gateVal (v : List Bool) : Gate → Bool
  | .const b => b
  | .not i => !(v.getD i false)
  | .and i j => v.getD i false && v.getD j false
  | .or i j => v.getD i false || v.getD j false

private def gateValues : List Gate → List Bool → List Bool
  | [], _ => []
  | g::gs, v =>
    let b := gateVal v g
    b :: gateValues gs (v++[b])

private theorem len_values (gs : List Gate) (v : List Bool) : (gateValues gs v).length=gs.length := by
  induction gs generalizing v <;> simp [gateValues, *]

private theorem fold_values (gs : List Gate) (v : List Bool) :
    gs.foldl (fun w g => w++[gateVal w g]) v=v++gateValues gs v := by
  induction gs generalizing v with
  | nil => simp [gateValues]
  | cons g gs ih => simp [List.foldl_cons,ih,gateValues,List.append_assoc]

private theorem eval_values {n : ℕ} (C : Circuit n) (v : List Bool) :
    C.eval v=(gateValues C.gates v).getLastD false := by
  change ((C.gates.foldl (fun w g => w++[gateVal w g]) v).drop v.length).getLastD false=_
  rw [fold_values]; simp

private theorem gate_rows (gs : List Gate) (w v : List Bool) :
    rowsEval (w++v) (gs.map (gateRow w.length))=(w++v)++gateValues gs v := by
  have wire (x : List Bool) (i : ℕ) : (w++x).getD (w.length+i) false=x.getD i false := by
    rw [List.getD_append_right _ _ _ _ (by omega)]; simp
  have one (x : List Bool) (g : Gate) : (gateRow w.length g).eval (w++x)=gateVal x g := by
    cases g <;> simp [gateRow,Expr.eval,gateVal,wire,-List.getD_eq_getElem?_getD]
  induction gs generalizing v with
  | nil => simp [rowsEval,gateValues]
  | cons g gs ih =>
    simp only [List.map_cons,rowsEval,List.foldl_cons,one]
    rw [List.append_assoc]
    change rowsEval (w++(v++[gateVal v g])) _=_
    rw [ih]; simp [gateValues,List.append_assoc]

/-- Append a published circuit after any earlier rows. Its inputs occupy
the contiguous block beginning at base. The extra row copies the answer
or emits false for a circuit with no gates. -/
def embeddedRows {n : ℕ} (base : ℕ) (C : Circuit n) : List Expr :=
  C.gates.map (gateRow base) ++
  [if C.gates.isEmpty then .lit false else .wire (base+n+C.gates.length-1)]

theorem embedded_valid {n : ℕ} (base : ℕ) (C : Circuit n) :
    rowsValid (base+n) (embeddedRows base C) := by
  intro j hj
  unfold embeddedRows at hj ⊢
  by_cases h : j < C.gates.length
  · rw [List.getElem_append_left (by simpa using h),List.getElem_map]
    have valid := C.wf j h
    cases eq : C.gates[j] <;> rw [eq] at valid <;> simp_all [Gate.refs,gateRow,Expr.Valid] <;> omega
  · simp only [List.length_append,List.length_map,List.length_singleton] at hj
    obtain rfl : j=C.gates.length := by omega
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_map,Nat.sub_self,List.getElem_cons_zero]
    split
    · trivial
    · change base+n+C.gates.length-1 < base+n+C.gates.length
      have : 0 < C.gates.length := by cases eq : C.gates <;> simp_all
      omega

theorem embedded_size {n : ℕ} (base : ℕ) (C : Circuit n) :
    (embeddedRows base C).length=C.gates.length+1 ∧
    ((embeddedRows base C).map Expr.cost).sum≤3*C.gates.length+1 := by
  have cost (gs : List Gate) : ((gs.map (gateRow base)).map Expr.cost).sum≤3*gs.length := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      cases g <;> simp only [gateRow,Expr.cost] <;> omega
  constructor
  · simp [embeddedRows]
  · have bound := cost C.gates
    unfold embeddedRows
    rw [List.map_append,List.sum_append]
    split <;> simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost] <;> omega

theorem embedded_eval {n : ℕ} (C : Circuit n) (w x : List Bool) (len : x.length=n) :
    ∃ out : List Bool, out.length=C.gates.length ∧
      rowsEval (w++x) (embeddedRows w.length C)=(w++x)++out++[C.eval x] := by
  let out := gateValues C.gates x
  have size : out.length=C.gates.length := len_values .. 
  refine ⟨out,size,?_⟩
  unfold embeddedRows
  simp only [rowsEval,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change rowsEval (w++x) (C.gates.map _) ++ [Expr.eval (rowsEval (w++x) (C.gates.map (gateRow w.length))) _] = _
  rw [gate_rows]
  change (w++x)++out++[(if C.gates.isEmpty then Expr.lit false else .wire _).eval ((w++x)++out)] = _
  rw [eval_values]
  congr 2
  by_cases empty : C.gates.isEmpty
  · simp [show C.gates=[] by simpa using empty,gateValues,Expr.eval]
  · rw [if_neg empty]; simp only [Expr.eval]
    have pos : 0 < out.length := by rw [size]; cases eq : C.gates <;> simp_all
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_append,len]; omega)]
    rw [show w.length+n+C.gates.length-1-(w++x).length=out.length-1 by simp [len]; omega]
    cases eq : out using List.reverseRecOn with
    | nil => simp [eq] at pos
    | append_singleton ys y =>
      change (ys++[y]).getD ((ys++[y]).length-1) false = out.getLastD false
      rw [eq]; simp [List.getD_eq_getElem?_getD]

end MixedORAM.PublicRead.CrossingCircuit
end

/- CrossingCircuitCall -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

theorem rowsValid_append {n : ℕ} {xs ys : List Expr}
    (first : rowsValid n xs) (second : rowsValid (n+xs.length) ys) :
    rowsValid n (xs++ys) := by
  intro i hi
  by_cases lt : i < xs.length
  · rw [List.getElem_append_left lt]; exact first i lt
  · rw [List.getElem_append_right (by omega : xs.length ≤ i)]
    simp only [List.length_append] at hi
    have same : n+i=n+xs.length+(i-xs.length) := by omega
    rw [same]; exact second _ (by omega)

private theorem gather (w : List Bool) (refs : List ℕ) (bound : ∀ i∈refs, i<w.length) (extra : List Bool) :
    rowsEval (w++extra) (refs.map Expr.wire) =
      (w++extra)++refs.map (fun i => w.getD i false) := by
  induction refs generalizing extra with
  | nil => simp [rowsEval]
  | cons i refs ih =>
    have lt := bound i (by simp)
    have rest : ∀ h∈refs, h<w.length := fun h hh => bound h (by simp [hh])
    simp only [List.map_cons,rowsEval,List.foldl_cons,Expr.eval,List.getD_append _ _ _ _ lt]
    rw [List.append_assoc]
    change rowsEval (w++(extra++[w.getD i false])) _=_
    rw [ih rest]; simp [List.append_assoc]

/-- Invoke a circuit on any list of earlier wires. A wire may occur more
than once and arguments need not be adjacent. -/
def callRows {n : ℕ} (top : ℕ) (refs : List ℕ) (C : Circuit n) :=
  refs.map Expr.wire ++ embeddedRows top C

theorem call_valid {n top : ℕ} {refs : List ℕ} (C : Circuit n) (len : refs.length=n)
    (bound : ∀ i∈refs, i<top) : rowsValid top (callRows top refs C) := by
  apply rowsValid_append
  · intro j hj
    simp only [List.getElem_map,Expr.Valid]
    have := bound _ (List.getElem_mem (l:=refs) (n:=j) (by simpa using hj))
    omega
  · simpa [len] using embedded_valid top C

theorem call_size {n top : ℕ} {refs : List ℕ} (C : Circuit n) (len : refs.length=n) :
    (callRows top refs C).length=n+C.gates.length+1 ∧
    ((callRows top refs C).map Expr.cost).sum≤n+3*C.gates.length+1 := by
  have price : ((refs.map Expr.wire).map Expr.cost).sum=refs.length := by
    clear len
    induction refs with
    | nil => rfl
    | cons i refs ih => simp only [List.map_cons,List.sum_cons,Expr.cost,List.length_cons,ih]; omega
  obtain ⟨length,cost⟩ := embedded_size top C
  simp only [callRows,List.length_append,List.length_map,len,List.map_append,List.sum_append,price,length]
  omega

theorem call_eval {n : ℕ} (refs : List ℕ) (C : Circuit n) (w : List Bool) (len : refs.length=n)
    (bound : ∀ i∈refs, i<w.length) :
    ∃ hidden : List Bool, hidden.length=n+C.gates.length ∧
      rowsEval w (callRows w.length refs C)=w++hidden++[C.eval (refs.map (fun i => w.getD i false))] := by
  let x := refs.map (fun i => w.getD i false)
  have hx : x.length=n := by simp [x,len]
  obtain ⟨out,size,ev⟩ := embedded_eval C w x hx
  have selected : rowsEval w (refs.map Expr.wire)=w++x := by
    simpa only [List.append_nil,x] using gather w refs bound []
  refine ⟨x++out,by simp [hx,size],?_⟩
  simp only [callRows,rowsEval,List.foldl_append]
  change rowsEval (rowsEval w (refs.map Expr.wire)) (embeddedRows w.length C)=_
  rw [selected,ev]; simp only [List.append_assoc,x]

end MixedORAM.PublicRead.CrossingCircuit
end

/- CrossingCircuitComposition -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

private def price (n g : ℕ) := n+3*g+1

private theorem parallelRows {n : ℕ} (cs : List (Circuit n)) :
    ∃ rows : List Expr, ∃ refs : List ℕ, rowsValid n rows ∧ refs.length=cs.length ∧
      (∀ i∈refs, i<n+rows.length) ∧
      (rows.map Expr.cost).sum≤(cs.map (fun C => price n C.gates.length)).sum ∧
      ∀ x : List Bool, x.length=n → ∃ tail : List Bool, tail.length=rows.length ∧
        rowsEval x rows=x++tail ∧ refs.map (fun i => (x++tail).getD i false)=cs.map (fun C => C.eval x) := by
  induction cs using List.reverseRecOn with
  | nil => exact ⟨[],[],by simp [rowsValid],rfl,by simp,by simp,fun x _ => ⟨[],rfl,by simp [rowsEval],rfl⟩⟩
  | append_singleton cs C ih =>
    obtain ⟨rows,refs,valid,rlen,low,cost,ev⟩ := ih
    let top := n+rows.length
    let block := callRows top (List.range n) C
    let last := top+n+C.gates.length
    have bound (i : ℕ) (hi : i∈List.range n) : i<top := by
      have := List.mem_range.mp hi; dsimp [top]; omega
    obtain ⟨bl,bc⟩ := call_size (top:=top) (refs:=List.range n) C (by simp)
    change block.length=_ at bl
    refine ⟨rows++block,refs++[last],rowsValid_append valid (call_valid C (by simp) bound),by simp [rlen],?_,?_,?_⟩
    · intro i hi; simp only [List.mem_append,List.mem_singleton] at hi
      simp only [List.length_append,bl]
      rcases hi with hi|rfl
      · have := low i hi; omega
      · dsimp [last,top]; omega
    · simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      dsimp only [price]; change ((rows.map Expr.cost).sum+(block.map Expr.cost).sum)≤_
      dsimp only [price] at cost
      change (block.map Expr.cost).sum ≤ _ at bc
      omega
    · intro x hx
      obtain ⟨tail,ht,hr,hs⟩ := ev x hx
      let w := x++tail
      have hw : w.length=top := by simp [w,top,hx,ht]
      obtain ⟨hidden,hh,hb⟩ := call_eval (List.range n) C w (by simp) (by simpa only [hw] using bound)
      have inputs : (List.range n).map (fun i => w.getD i false)=x := by
        apply List.ext_getElem
        · simp [hx]
        · intro j h1 h2
          simp only [List.getElem_map,List.getElem_range]
          rw [show w.getD j false=x.getD j false from List.getD_append _ _ _ _ h2]
          simp [List.getD_eq_getElem?_getD,h2]
      rw [hw,inputs] at hb
      refine ⟨tail++hidden++[C.eval x],by simp [ht,hh,bl],?_,?_⟩
      · simp only [rowsEval,List.foldl_append] at hr ⊢
        rw [hr]; change rowsEval w block=_
        rw [hb]; simp [w,List.append_assoc]
      · have old (i : ℕ) (hi : i∈refs) :
            (w++(hidden++[C.eval x])).getD i false=w.getD i false :=
          List.getD_append _ _ _ _ (hw ▸ low i hi)
        have lastval : (w++hidden++[C.eval x]).getD last false=C.eval x := by
          have idx : last=(w++hidden).length := by simp [last,hw,hh]; omega
          rw [idx]; simp [List.getD_eq_getElem?_getD]
        simp only [List.map_append,List.map_cons,List.map_nil]
        congr 1
        · rw [←hs]; apply List.map_congr_left; intro i hi
          simpa only [w,List.append_assoc] using old i hi
        · simpa only [List.cons.injEq,and_true,w,List.append_assoc] using lastval

/-- Compose a Boolean circuit with a parallel bank on a common input. Gate
cost is additive in all bank gates, even when the output circuit reuses a value. -/
theorem parallel_compose {n : ℕ} (cs : List (Circuit n)) (D : Circuit cs.length) :
    ∃ C : Circuit n, C.gates.length ≤ (cs.map (fun B => n+3*B.gates.length+1)).sum+
      (cs.length+3*D.gates.length+1)+1 ∧
      ∀ x : List Bool, x.length=n → C.eval x=D.eval (cs.map (fun B => B.eval x)) := by
  obtain ⟨rows,refs,valid,len,bound,price',ev⟩ := parallelRows cs
  let top := n+rows.length
  let block := callRows top refs D
  have ok := rowsValid_append valid (call_valid D len bound)
  obtain ⟨bl,bc⟩ := call_size (top:=top) (refs:=refs) D len
  change block.length=_ at bl
  let last := top+cs.length+D.gates.length
  obtain ⟨C,size,run⟩ := compile_rows n (rows++block) ok last (by simp only [List.length_append,bl]; dsimp [last,top]; omega)
  refine ⟨C,?_,?_⟩
  · rw [size,List.map_append,List.sum_append]; dsimp only [price] at price'
    change (block.map Expr.cost).sum≤_ at bc; omega
  · intro x hx
    obtain ⟨tail,ht,hr,hs⟩ := ev x hx
    have hw : (x++tail).length=top := by simp [top,hx,ht]
    obtain ⟨hidden,hh,hb⟩ := call_eval refs D (x++tail) len (by simpa only [hw] using bound)
    rw [hw,hs] at hb
    rw [run x hx]; simp only [rowsEval,List.foldl_append] at hr ⊢; rw [hr]
    change (rowsEval (x++tail) block).getD last false=_
    rw [hb,show last=(x++tail++hidden).length by simp [last,hw,hh]; omega]
    simp [List.getD_eq_getElem?_getD]

end MixedORAM.PublicRead.CrossingCircuit
end

/- CutoffPrivacyComplete -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead
open KarpLiptonOM CrossingCircuit MachineCircuit

private def poly (f : ℕ → ℕ) := ∃ e : ℕ, ∀ κ, f κ≤(κ+2)^e
private theorem p_const (c : ℕ) : poly (fun _ => c) :=
  ⟨c,fun κ => (Nat.lt_two_pow_self (n:=c)).le.trans (Nat.pow_le_pow_left (by omega : 2≤κ+2) c)⟩
private theorem p_add {f g : ℕ → ℕ} (hf : poly f) (hg : poly g) : poly (fun κ => f κ+g κ) := by
  obtain ⟨a,ha⟩ := hf; obtain ⟨b,hb⟩ := hg
  refine ⟨max a b+1,fun κ => ?_⟩
  have base : 1≤κ+2 := by omega
  have x := (ha κ).trans (Nat.pow_le_pow_right base (le_max_left a b))
  have y := (hb κ).trans (Nat.pow_le_pow_right base (le_max_right a b))
  change f κ+g κ ≤ _
  rw [pow_succ]; have := Nat.mul_le_mul_left ((κ+2)^(max a b)) (by omega : 2≤κ+2); omega
private theorem p_mul {f g : ℕ → ℕ} (hf : poly f) (hg : poly g) : poly (fun κ => f κ*g κ) := by
  obtain ⟨a,ha⟩ := hf; obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun κ => (Nat.mul_le_mul (ha κ) (hb κ)).trans_eq (pow_add _ _ _).symm⟩
private theorem p_half {f : ℕ → ℕ} (hf : poly f) : poly (fun κ => f κ/2) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨a,fun κ => (Nat.div_le_self _ _).trans (ha κ)⟩

private def finalSize (M : OracleTM) (n t : ℕ) :=
  2*n+3*machineSize M n t+3*(7*(n/2)+2)+10

private theorem size_poly (M : OracleTM) (u e : ℕ) :
    poly (fun κ => finalSize M ((κ+2)^u) ((κ+2)^e)) := by
  have hw (w : ℕ) : poly (fun κ => (κ+2)^w) := ⟨w,fun _ => le_rfl⟩
  unfold finalSize machineSize machineWidth
  repeat' first | exact hw _ | exact p_const _ | apply p_add | apply p_mul | apply p_half

private theorem clock_or_overflow (M : OracleTM) (κ n t : ℕ) :
    ∃ C : Circuit n, C.gates.length ≤ finalSize M n t ∧
      ∀ (z : List Bool) (flag : Bool) (payload : List Bool), (encStr z ++ flag::payload).length<n →
        C.eval (LaconicBarrier.padIn n (encStr z ++ flag::payload)) =
          (decide ((M.run ∅ t (M.init (tupleEnc [LaconicBarrier.unary κ,encStr z,flag::payload]))).work.head =
             some (M.ι (some true))) || flag) := by
  obtain ⟨U,su,eu⟩ := clocked_event_circuit M κ n t
  obtain ⟨V,sv,ev⟩ := cutoff_overflow_circuit n
  let gate : Circuit 2 := ⟨[.or 0 1],by intro i hi j hj; obtain rfl : i=0 := by simpa using hi
                                        simp [Gate.refs] at hj; omega⟩
  obtain ⟨C,sc,sem⟩ := parallel_compose [U,V] gate
  refine ⟨C,?_,?_⟩
  · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at sc
    dsimp [gate,finalSize] at sc ⊢; omega
  · intro z flag payload room
    let v := LaconicBarrier.padIn n (encStr z++flag::payload)
    have hv : v.length=n := by simp [v,LaconicBarrier.padIn]; omega
    rw [sem v hv]
    change (U.eval v || V.eval v)=_
    rw [eu z _ room, ev z flag payload room]

theorem cutoff_circuit_compilation : CutoffCircuitCompilation := by
  classical
  intro k A d π hπ S hs E machine c
  obtain ⟨u,room⟩ := cutoff_input_poly hπ S hs c
  obtain ⟨M,e,clock⟩ := cutoff_event_machine_clock hπ S hs c E machine
  let n := fun κ : ℕ => (κ+2)^u
  let t := fun κ : ℕ => (κ+2)^e
  choose C size sem using fun κ => clock_or_overflow M κ (n κ) (t κ)
  let D : NoisyOWMPC.Distinguisher := ⟨n,C⟩
  obtain ⟨v,price⟩ := size_poly M u e
  refine ⟨D,⟨max u v,fun κ => ⟨Nat.pow_le_pow_right (by omega : 1≤κ+2) (le_max_left _ _),
    ((size κ).trans (price κ)).trans (Nat.pow_le_pow_right (by omega : 1≤κ+2) (le_max_right _ _))⟩⟩,?_⟩
  intro κ ρ j tr ht
  let b := 64*(κ+2)^c
  let cut := truncTrace b (flatTrace tr)
  have len := room κ ρ j (A κ (π κ)) tr ht
  have fits : (encStr (S.gen κ ρ).z ++ encTrunc cut).length<n κ := Nat.lt_of_succ_le len
  have compute := sem κ (S.gen κ ρ).z cut.2 (cut.1.flatMap encSym) fits
  change (C κ).eval (LaconicBarrier.padIn (n κ) (encStr _ ++ encTrunc cut)) = _
  refine compute.trans ?_
  by_cases short : symProbes (flatTrace tr) ≤ b
  · have h := clock κ ρ j (A κ (π κ)) tr ht short
    have hs' : symProbes (flatTrace tr) ≤ 64*(κ+2)^c := short
    simp [cut,truncTrace,short,hs',b,encTrunc,t] at h ⊢
    rw [←h]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun hp => decide_eq_true hp, fun hp => of_decide_eq_true hp⟩
  · simp [cut,truncTrace,short,b] at *

end MixedORAM.PublicRead
end

namespace MixedORAM.PublicRead

theorem lemma_A_3 :
    (∀ (n w m a : ℕ) (k : LeakKind) (I : Impl n w m a) (Nbar : ℕ) (δ : ENNReal),
      StatPrivate k I Nbar δ →
      ∀ {ζ : Type}
        (σ : PMF ((Fin n → BitVec w) × List (Request n w) × List (Request n w) × ζ)),
        (∀ x ∈ σ.support, Comparable k x.2.1 x.2.2.1 ∧ x.2.1.length ≤ Nbar) →
        ∀ E : ζ → Trace a → Prop,
          pexp σ (fun x => (I.traceDist x.1 x.2.1).toOuterMeasure {tr | E x.2.2.2 tr}) ≤
            pexp σ (fun x => (I.traceDist x.1 x.2.2.1).toOuterMeasure {tr | E x.2.2.2 tr}) + δ) ∧
    (∀ (k : LeakKind) (A : Family), CompPrivate k A →
      ∀ (d : ℕ) (π : ℕ → Params), (∀ κ, (π κ).Within d κ) →
        ∀ S : Sampler π, S.Valid k →
          ∀ E : (κ : ℕ) → List Bool → Trace (π κ).a → Bool,
            LaconicBarrier.PolyTimeOn (ι := (κ : ℕ) × List Bool × Trace (π κ).a)
              (fun i => [LaconicBarrier.unary i.1, encStr i.2.1,
                encTrunc (flatTrace i.2.2, false)])
              (fun i => [E i.1 i.2.1 i.2.2]) →
            (∃ c : ℕ, ∀ κ, samplerExpProbes A S κ true ≤ ((κ + 2 : ℕ) : ENNReal) ^ c) →
            ∃ ν : ℕ → ℝ, NoisyOWMPC.Negligible ν ∧ ∀ κ,
              samplerEventProb A S E κ false - 1 / 64 - ν κ ≤
                samplerEventProb A S E κ true) :=
  lemma_A_3_of_circuit_compilation cutoff_circuit_compilation

end MixedORAM.PublicRead
end

open MixedORAM.PublicRead
theorem solution :
    (∀ (n w m a : ℕ) (k : LeakKind) (I : Impl n w m a) (Nbar : ℕ) (δ : ENNReal),
      StatPrivate k I Nbar δ →
      ∀ {ζ : Type}
        (σ : PMF ((Fin n → BitVec w) × List (Request n w) × List (Request n w) × ζ)),
        (∀ x ∈ σ.support, Comparable k x.2.1 x.2.2.1 ∧ x.2.1.length ≤ Nbar) →
        ∀ E : ζ → Trace a → Prop,
          pexp σ (fun x => (I.traceDist x.1 x.2.1).toOuterMeasure {tr | E x.2.2.2 tr}) ≤
            pexp σ (fun x => (I.traceDist x.1 x.2.2.1).toOuterMeasure {tr | E x.2.2.2 tr}) + δ) ∧
    (∀ (k : LeakKind) (A : Family), CompPrivate k A →
      ∀ (d : ℕ) (π : ℕ → Params), (∀ κ, (π κ).Within d κ) →
        ∀ S : Sampler π, S.Valid k →
          ∀ E : (κ : ℕ) → List Bool → Trace (π κ).a → Bool,
            LaconicBarrier.PolyTimeOn (ι := (κ : ℕ) × List Bool × Trace (π κ).a)
              (fun i => [LaconicBarrier.unary i.1, encStr i.2.1,
                encTrunc (flatTrace i.2.2, false)])
              (fun i => [E i.1 i.2.1 i.2.2]) →
            (∃ c : ℕ, ∀ κ, samplerExpProbes A S κ true ≤ ((κ + 2 : ℕ) : ENNReal) ^ c) →
            ∃ ν : ℕ → ℝ, NoisyOWMPC.Negligible ν ∧ ∀ κ,
              samplerEventProb A S E κ false - 1 / 64 - ν κ ≤
                samplerEventProb A S E κ true) := MixedORAM.PublicRead.lemma_A_3
#print axioms solution
