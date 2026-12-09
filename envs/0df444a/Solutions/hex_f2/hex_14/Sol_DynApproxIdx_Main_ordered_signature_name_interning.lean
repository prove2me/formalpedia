-- Prove2me | solution 1 for DynApproxIdx.Main.ordered_signature_name_interning
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:23:02.37166+00:00
-- url     : https://prove2.me/submissions/e458513d-0bdb-4742-a1cd-5dd7b0900705

import Definitions.hex_c0.hex_cb.Def_DynApproxIdx_Main_OrderedNameTable
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice
open DynApproxIdx.Main OrderedNameTable MeasuredSequence
private theorem inj : Function.Injective digits := by rintro x y e;cases x <;> cases y <;> simp_all [digits]
private theorem joins (a b : List Entry) : lastKey (a++b)=orderOps.combine (lastKey a) (lastKey b) := by
  cases h : b.getLast? <;> simp [lastKey,orderOps,List.getLast?_append,h]
private abbrev seqOK := measured_sequence_splice Entry Measure orderOps lastKey (fun _ => rfl) joins
private theorem facts {h : ℕ} {a : Node} (g : Good orderOps h a) :
    a.count=a.contents.length ∧ ∃ x∈a.contents, a.measure=some (digits x.1) ∧
      ∀ (sorted : a.contents.Pairwise (fun i j => digits i.1 < digits j.1)), ∀ z∈a.contents,digits z.1 ≤ digits x.1 := by
  obtain ⟨eq,_,num,lb,_⟩ := seqOK.2 h a g
  have pos : 0 < 2^h := by positivity
  have ne : a.contents≠[] := by intro nil;simp [nil] at num;omega
  let x := a.contents.getLast ne
  refine ⟨num,x,List.getLast_mem ne,by simp [eq,lastKey,List.getLast?_eq_getLast ne,x],?_⟩
  intro sorted z mem
  have form := List.dropLast_append_getLast ne
  change a.contents.dropLast++[x]=a.contents at form
  rw [←form] at sorted mem
  rcases List.mem_append.mp mem with l|r
  · exact le_of_lt ((List.pairwise_append.mp sorted).2.2 z l x (by simp))
  · simpa using List.mem_singleton.mp r ▸ (le_refl (digits z.1))
private def Below (k : Key) (xs : List Entry) := ∀ x∈xs,digits x.1 < digits k
private def Above (k : Key) (xs : List Entry) := ∀ x∈xs,digits k < digits x.1
private structure Location (k : Key) (xs : List Entry) (r : Result) : Prop where
  cuts : ∃ a b : List Entry, xs=a++b ∧ r.rank=a.length ∧ Below k a ∧ (∀ x∈b,digits k ≤ digits x.1)
  hits : ∀ n, r.found=some n ↔ (k,n)∈xs
private theorem small_side (k : Key) (a : Node) {h : ℕ} (g : Good orderOps h a)
    (sorted : a.contents.Pairwise (fun i j => digits i.1 < digits j.1)) (cmp : ¬digits k ≤ a.measure.getD []) :
    Below k a.contents := by
  obtain ⟨_,x,_,e,m⟩ := facts g
  rw [e] at cmp
  exact fun z hz => lt_of_le_of_lt (m sorted z hz) (lt_of_not_ge cmp)
private theorem large_side (k : Key) (a : Node) (b : List Entry) {h : ℕ} (g : Good orderOps h a)
    (cross : ∀ x∈a.contents,∀ y∈b,digits x.1 < digits y.1) (cmp : digits k ≤ a.measure.getD []) :
    Above k b := by
  obtain ⟨_,x,hx,e,_⟩ := facts g
  rw [e] at cmp
  exact fun z hz => lt_of_le_of_lt cmp (cross x hx z hz)
private theorem keep_left {k : Key} {a b : List Entry} {r : Result} (z : Location k a r) (above : Above k b) :
    Location k (a++b) (shift 0 r) := by
  obtain ⟨⟨p,s,eq,num,lo,hi⟩,hits⟩ := z
  refine ⟨⟨p,s++b,by simp [eq],by simpa [shift] using num,lo,?_⟩,?_⟩
  · intro x hx;exact (List.mem_append.mp hx).elim (hi x) (fun u => (above x u).le)
  · intro n;change r.found=some n ↔ _
    rw [hits,List.mem_append];simp [show (k,n)∉b by intro inb;exact lt_irrefl _ (above _ inb)]
private theorem keep_right {k : Key} {a b : List Entry} {r : Result} (below : Below k a) (z : Location k b r) :
    Location k (a++b) (shift a.length r) := by
  obtain ⟨⟨p,s,eq,num,lo,hi⟩,hits⟩ := z
  refine ⟨⟨a++p,s,by simp [eq],by simp [shift,num],?_,hi⟩,?_⟩
  · intro x hx;exact (List.mem_append.mp hx).elim (below x) (lo x)
  · intro n;change r.found=some n ↔ _
    rw [hits,List.mem_append];simp [show (k,n)∉a by intro ina;exact lt_irrefl _ (below _ ina)]
private theorem search_ok (k : Key) {h : ℕ} {t : Node} (g : Good orderOps h t)
    (sorted : t.contents.Pairwise (fun i j => digits i.1 < digits j.1)) :
    Location k t.contents (search k t) ∧ (search k t).visits=h+1 := by
  induction g with
  | leaf e =>
    obtain ⟨x,n⟩ := e
    by_cases sm : digits x < digits k
    · have ne : x≠k := by rintro rfl;exact lt_irrefl _ sm
      simp only [tip,Tree.contents,search,sm,ite_true]
      exact ⟨⟨⟨[(x,n)],[],by simp,rfl,by simpa [Below] using sm,by simp⟩,by simp [Ne.symm ne]⟩,trivial⟩
    · simp only [tip,Tree.contents,search,sm,ite_false]
      refine ⟨⟨⟨[],[(x,n)],rfl,rfl,by simp [Below],by simpa using le_of_not_gt sm⟩,?_⟩,trivial⟩
      by_cases e : x=k
      · subst x;simp [eq_comm]
      · simp [e,Ne.symm e]
  | @two h a b ga gb ia ib =>
    change (a.contents++b.contents).Pairwise _ at sorted
    obtain ⟨sa,sb,ab⟩ := List.pairwise_append.mp sorted
    have ⟨va,ca⟩ := ia sa
    have ⟨vb,cb⟩ := ib sb
    have size := (facts ga).1
    by_cases test : digits k ≤ a.measure.getD []
    · exact ⟨by simpa [pair,search,test,Tree.contents] using keep_left va (large_side k a _ ga ab test),
        by simp [pair,search,test,shift,ca];omega⟩
    · exact ⟨by simpa [pair,search,test,Tree.contents,size] using keep_right (small_side k a ga sa test) vb,
        by simp [pair,search,test,shift,cb];omega⟩
  | @three h a b c ga gb gc ia ib ic =>
    change ((a.contents++b.contents)++c.contents).Pairwise _ at sorted
    obtain ⟨sab,sc,bc⟩ := List.pairwise_append.mp sorted
    obtain ⟨sa,sb,ab⟩ := List.pairwise_append.mp sab
    obtain ⟨va,ca⟩ := ia sa
    obtain ⟨vb,cb⟩ := ib sb
    obtain ⟨vc,cc⟩ := ic sc
    have size := (facts ga).1
    have size' := (facts gb).1
    by_cases ta : digits k ≤ a.measure.getD []
    · have above : Above k (b.contents++c.contents) := large_side k a _ ga (fun x hx y hy =>
        (List.mem_append.mp hy).elim (ab x hx y) (bc x (List.mem_append_left _ hx) y)) ta
      exact ⟨by simpa [triple,search,ta,Tree.contents,List.append_assoc] using keep_left va above,
        by simp [triple,search,ta,shift,ca];omega⟩
    · have lower := small_side k a ga sa ta
      by_cases tb : digits k ≤ b.measure.getD []
      · have upper := large_side k b c.contents gb (fun x hx => bc x (List.mem_append_right _ hx)) tb
        have loc := keep_right lower (keep_left vb upper)
        have eq : Location k (a.contents++(b.contents++c.contents)) (shift a.contents.length (search k b)) :=
          ⟨by simpa [shift] using loc.cuts,loc.hits⟩
        exact ⟨by simpa [triple,search,ta,tb,Tree.contents,List.append_assoc,size] using eq,
          by simp [triple,search,ta,tb,shift,cb];omega⟩
      · have lowb := small_side k b gb sb tb
        have lower2 : Below k (a.contents++b.contents) := fun x hx => (List.mem_append.mp hx).elim (lower x) (lowb x)
        exact ⟨by simpa [triple,search,ta,tb,Tree.contents,size,size'] using keep_right lower2 vc,
          by simp [triple,search,ta,tb,shift,cc];omega⟩
private theorem population (t : Table) (ok : Sound orderOps t) : count t=(flatten t).length := by
  cases t with
  | none => rfl
  | some t => simpa [count,flatten] using (facts (ok t rfl)).1
private theorem known (t : Table) (k : Key) (ok : valid t) :
    Location k (flatten t) (lookup k t) ∧ (lookup k t).visits ≤ 1+Nat.log 2 (count t) := by
  cases t with
  | none => exact ⟨⟨⟨[],[],rfl,rfl,by simp [Below],by simp⟩,by simp [lookup,flatten]⟩,by simp [lookup,count]⟩
  | some t =>
    have g := ok.1 t rfl
    have sort := ok.2.1
    change (flatten (some t)).Pairwise _ at sort
    have ⟨e,c⟩ := search_ok k g (by simpa [flatten] using sort)
    have h := (seqOK.2 _ _ g).2.2.2.1
    have pos : 0 < t.count := lt_of_lt_of_le (by positivity) h
    have height : t.height ≤ Nat.log 2 t.count := (Nat.le_log_iff_pow_le (by decide) pos.ne').mpr h
    exact ⟨by simpa [flatten,lookup] using e,by simp [lookup,count,c];omega⟩
private theorem unique (xs : List Entry) (sort : xs.Pairwise (fun i j => digits i.1 < digits j.1))
    (k : Key) (a b : ℕ) (ma : (k,a) ∈ xs) (mb : (k,b) ∈ xs) : a=b := by
  induction xs with
  | nil => simp at ma
  | cons x xs ih =>
    obtain ⟨head,ss⟩ := List.pairwise_cons.mp sort
    rcases List.mem_cons.mp ma with ha|tailA
    · rcases List.mem_cons.mp mb with hb|tailB
      · exact (Prod.mk.inj (ha.trans hb.symm)).2
      · subst x;exact False.elim (lt_irrefl (digits k) (head (k,b) tailB))
    · rcases List.mem_cons.mp mb with hb|tailB
      · subst x;exact False.elim (lt_irrefl (digits k) (head (k,a) tailA))
      · exact ih ss tailA tailB
theorem solution (t : Table) (k : Key) (ok : valid t) :
    let z := intern t k
    valid z.2 ∧ (k,z.1)∈flatten z.2 ∧
    (∀ e : Entry, e∈flatten z.2 ↔ e∈flatten t ∨ e=(k,z.1)) ∧
    (∀ n, (k,n)∈flatten t → z.1=n ∧ z.2=t) ∧
    count z.2 ≤ count t+1 ∧ (lookup k t).visits ≤ 1+Nat.log 2 (count t) := by
  intro z
  obtain ⟨loc,visits⟩ := known t k ok
  have ⟨⟨a,b,eq,rank,lo,hi⟩,hits⟩ := loc
  cases e : (lookup k t).found with
  | some n =>
    have ex := (hits n).mp e
    have res : z=(n,t) := by simp [z,intern,e]
    rw [res]
    exact ⟨ok,ex,fun x => ⟨Or.inl,fun h => h.elim id (fun u => u ▸ ex)⟩,
      fun j hj => ⟨unique _ ok.2.1 k n j ex hj,rfl⟩,by simp,visits⟩
  | none =>
    let n := count t
    let x : Entry := (k,n)
    let u := splice orderOps t (lookup k t).rank 0 (some (tip orderOps x))
    have state : z=(n,u) := by simp [z,intern,e,n,u,x]
    rw [state]
    have newok : Sound orderOps (some (tip orderOps x)) := by intro p hx;obtain rfl := Option.mem_some_iff.mp hx;exact Good.leaf _
    obtain ⟨su,form⟩ := seqOK.1 t _ (lookup k t).rank 0 ok.1 newok
    have data : flatten u=a++x::b := by
      rw [eq,rank,List.take_left,List.drop_left,List.drop_zero] at form
      simpa only [u,rank,flatten,Option.toList_some,
        List.flatMap_cons,tip,Tree.contents,List.flatMap_nil,List.append_nil,List.append_assoc,List.singleton_append] using form
    have abs (j : ℕ) : (k,j)∉flatten t := by intro h;have := (hits j).mpr h;rw [e] at this;contradiction
    have strict (p : Entry) (hp : p∈b) : digits k < digits p.1 := by
      apply lt_of_le_of_ne (hi p hp)
      intro he
      have g := inj he
      apply abs p.2
      rw [eq];exact List.mem_append_right _ (by simpa [g] using hp)
    have sort := ok.2.1
    change (flatten t).Pairwise _ at sort
    rw [eq] at sort
    obtain ⟨sa,sb,ab⟩ := List.pairwise_append.mp sort
    have ordered : sorted u := by
      change (flatten u).Pairwise _;rw [data]
      apply List.pairwise_append.mpr
      refine ⟨sa,List.pairwise_cons.mpr ⟨strict,sb⟩,?_⟩
      intro q hq y hy;rcases List.mem_cons.mp hy with rfl|hb
      · exact lo q hq
      · exact ab q hq y hb
    have pop : count u=n+1 := by
      rw [population _ su,data];dsimp [n];rw [population _ ok.1,eq];simp;omega
    have names : (Names u).Perm (List.range (count u)) := by
      have old := ok.2.2
      unfold Names at old ⊢
      rw [eq,List.map_append] at old
      rw [pop,List.range_succ,data,List.map_append,List.map_cons]
      have move : (a.map Prod.snd++n::b.map Prod.snd).Perm ((a.map Prod.snd++b.map Prod.snd)++[n]) := by
        simpa [List.append_assoc] using List.Perm.append_left (a.map Prod.snd) (List.perm_append_comm (l₁:=[n]) (l₂:=b.map Prod.snd))
      exact move.trans (old.append_right [n])
    refine ⟨⟨su,ordered,names⟩,by rw [data];simp [x],?_,fun j h => False.elim (abs j h),by rw [pop],visits⟩
    intro q;rw [eq,data];simp [x,or_assoc,or_left_comm,or_comm]
