-- Prove2me | solution 1 for DynApproxIdx.Main.measured_anchor_catalog_edit
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:39:45.561104+00:00
-- url     : https://prove2.me/submissions/90788bf9-3221-4b34-8c7e-79104b26c065

import Definitions.hex_3e.hex_45.Def_DynApproxIdx_Main_MeasuredAnchorCatalogEdit
import Theorems.hex_20.hex_61.Thm_DynApproxIdx_Main_shared_recompression_depth
import Theorems.hex_40.hex_10.Thm_DynApproxIdx_Main_measured_recompression_edit
import Theorems.hex_ed.hex_23.Thm_DynApproxIdx_Main_measured_parse_fragment_endpoints
import Theorems.hex_76.hex_72.Thm_DynApproxIdx_Main_indexed_anchor_patch_coordinates
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice
import Theorems.hex_0d.hex_24.Thm_DynApproxIdx_Main_indexed_two_fringe_substring
import Theorems.hex_e2.hex_ca.Thm_DynApproxIdx_Main_indexed_anchor_edge_rows
open DynApproxIdx.Main DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.IndexedAnchorRows
open DynApproxIdx.Main.SubstringFringeView DynApproxIdx.Main.SubstringAnchorIndex DynApproxIdx.Main.IndexedFragmentKeys
open DynApproxIdx.Main.ClippedAnchor
variable {α β : Type} {o : Ops α β}
private theorem cache {h : ℕ} {t : Tree α β} (ok : Good o h t) :
    t.height=h ∧ t.count=t.contents.length ∧ 2^h ≤ t.count ∧ t.count ≤ 3^h := by
  induction ok with
  | leaf => simp [tip,DynApproxIdx.Main.MeasuredSequence.Tree.height,Tree.count,Tree.contents]
  | @two n a b va vb ia ib =>
    change a.height+1=n+1 ∧ a.count+b.count=(a.contents++b.contents).length ∧
      2^(n+1) ≤ a.count+b.count ∧ a.count+b.count ≤ 3^(n+1)
    simp only [List.length_append,pow_succ];omega
  | @three n a b c va vb vc ia ib ic =>
    change a.height+1=n+1 ∧ a.count+b.count+c.count=(a.contents++b.contents++c.contents).length ∧
      2^(n+1) ≤ a.count+b.count+c.count ∧ a.count+b.count+c.count ≤ 3^(n+1)
    simp only [List.length_append,pow_succ];omega
private theorem oriented_pair (o : Ops α β) (r : Bool) (a b : Tree α β) :
    oriented r (pairAt o r a b)=oriented r a++oriented r b := by cases r <;> simp [oriented,pairAt,pair,Tree.contents]
private theorem oriented_triple (o : Ops α β) (r : Bool) (a b c : Tree α β) :
    oriented r (tripleAt o r a b c)=oriented r a++oriented r b++oriented r c := by cases r <;> simp [oriented,tripleAt,triple,Tree.contents,List.append_assoc]
private theorem valid_pair (r : Bool) {h : ℕ} {a b : Tree α β} (x : Good o h a) (y : Good o h b) :
    Good o (h+1) (pairAt o r a b) := by cases r <;> first | exact .two x y | exact .two y x
private theorem valid_triple (r : Bool) {h : ℕ} {a b c : Tree α β} (x : Good o h a) (y : Good o h b) (z : Good o h c) :
    Good o (h+1) (tripleAt o r a b c) := by cases r <;> first | exact .three x y z | exact .three z y x

set_option linter.unusedSimpArgs false in
private theorem spine_ok (r : Bool) (gap height : ℕ) {t s : Tree α β}
    (ht : Good o (height+gap) t) (hs : Good o height s) :
    (spine o r gap t s).good o (height+gap) ∧ (spine o r gap t s).contents r=oriented r t++oriented r s := by
  induction gap generalizing t with
  | zero => exact ⟨⟨ht,hs⟩,rfl⟩
  | succ f ih =>
    cases ht with
    | two ha hb =>
      rename_i a b
      cases r
      · obtain ⟨g,e⟩ := ih hb
        cases eq : spine o false f b s with
        | one z =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [pair,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨valid_pair false ha g,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => a.contents++z) e
        | two z y =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [pair,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨valid_triple false ha g.1 g.2,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => a.contents++z) e
      · obtain ⟨g,e⟩ := ih ha
        cases eq : spine o true f a s with
        | one z =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [pair,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨valid_pair true hb g,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => b.contents.reverse++z) e
        | two z y =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [pair,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨valid_triple true hb g.1 g.2,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => b.contents.reverse++z) e
    | three ha hb hc =>
      rename_i a b c
      cases r
      · obtain ⟨g,e⟩ := ih hc
        cases eq : spine o false f c s with
        | one z =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [triple,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨valid_triple false ha hb g,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => a.contents++b.contents++z) e
        | two z y =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [triple,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨And.intro (valid_pair false ha hb) (valid_pair false g.1 g.2),?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => a.contents++b.contents++z) e
      · obtain ⟨g,e⟩ := ih ha
        cases eq : spine o true f a s with
        | one z =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [triple,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨valid_triple true hc hb g,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => c.contents.reverse++b.contents.reverse++z) e
        | two z y =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [triple,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨And.intro (valid_pair true hc hb) (valid_pair true g.1 g.2),?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => c.contents.reverse++b.contents.reverse++z) e
private theorem finish_ok (rev : Bool) (h : ℕ) (k : Pack α β) (g : k.good o h) :
    (∃ h', Good o h' (finish o rev k)) ∧ oriented rev (finish o rev k)=k.contents rev := by
  cases k with
  | one x => exact ⟨⟨h,g⟩,rfl⟩
  | two a b => exact ⟨⟨_,valid_pair rev g.1 g.2⟩,oriented_pair ..⟩
private theorem join_ok {a b : Tree α β} (ha : Good o a.height a) (hb : Good o b.height b) :
    Good o (join o a b).height (join o a b) ∧ (join o a b).contents=a.contents++b.contents := by
  unfold join
  split
  · rename_i h
    obtain ⟨g,e⟩ := spine_ok false (a.height-b.height) b.height (by rwa [show b.height+(a.height-b.height)=a.height by omega]) hb
    obtain ⟨⟨k,v⟩,f⟩ := finish_ok false _ _ g
    exact ⟨(cache v).1.symm ▸ v,f.trans e⟩
  · rename_i h
    obtain ⟨g,e⟩ := spine_ok true (b.height-a.height) a.height (by rwa [show a.height+(b.height-a.height)=b.height by omega]) ha
    obtain ⟨⟨k,v⟩,f⟩ := finish_ok true _ _ g
    have eq := congrArg List.reverse (f.trans e)
    exact ⟨(cache v).1.symm ▸ v,by simpa [oriented] using eq⟩
private theorem some_ok {h : ℕ} {a : Tree α β} (v : Good o h a) : Sound o (some a) := by
  intro t ht;rcases Option.mem_some_iff.mp ht with rfl;exact (cache v).1.symm ▸ v
private theorem no_tree : Sound o (none : Seq α β) := by simp [Sound]
private theorem cat_ok (a b : Seq α β) (ha : Sound o a) (hb : Sound o b) :
    Sound o (cat o a b) ∧ flatten (cat o a b)=flatten a++flatten b := by
  cases a with
  | none => exact ⟨hb,rfl⟩
  | some a =>
    cases b with
    | none => exact ⟨ha,by simp [cat,flatten]⟩
    | some b =>
      obtain ⟨g,e⟩ := join_ok (ha a rfl) (hb b rfl)
      exact ⟨some_ok g,by simp [cat,flatten,e]⟩
private theorem balance (t : RowSeq) (ok : Sound operations t) (N : ℕ) (cap : (flatten t).length ≤ N) :
    height t ≤ Nat.clog 2 (N+1) := by
  cases t with
  | none => simp [height]
  | some t =>
    have data:=cache (ok t rfl)
    simp [flatten] at cap
    change t.height≤_
    by_contra! h
    have grow:=Nat.pow_lt_pow_right (by decide : 1<2) h
    have covered:=Nat.le_pow_clog (by decide : 1<2) (N+1)
    omega

private theorem join_charge (a b : RowSeq) : joinCost a b ≤ max (height a) (height b)+1 := by
  cases a <;> cases b <;> simp [joinCost,height]
  omega

private theorem divide_cost (t : RowSeq) (i : ℕ) (ok : Sound operations t) :
    let part:=divide operations t i
    Sound operations part.1 ∧ Sound operations part.2 ∧ flatten part.1=(flatten t).take i ∧
    flatten part.2=(flatten t).drop i ∧ readSplit t i≤4*(height t+1)^2 := by
  cases t with
  | none => simp [divide,Sound,flatten,readSplit,height]
  | some t =>
    have spec:=measured_sequence_splice NumericRow ℕ operations weight (fun x => by simp [weight,operations])
      (fun a b => by simp [weight,operations])
    simpa [divide,flatten,readSplit,height] using (spec.2 t.height t (ok t rfl)).2.2.2.2.2 i

private theorem attach_ok (right : Bool) (t : RowSeq) (xs : List NumericRow) (ok : Sound operations t)
    (N : ℕ) (space : (flatten t).length+xs.length≤N) :
    let v:=attach right t xs
    Sound operations v.1 ∧ flatten v.1=(if right then flatten t++xs.reverse else xs++flatten t) ∧
    v.2≤xs.length*(Nat.clog 2 (N+1)+1) := by
  induction xs with
  | nil => simp [attach,ok]
  | cons x xs ih =>
    let z:=attach right t xs
    have less : (flatten t).length+xs.length≤N := by simpa using Nat.le_trans (by omega : (flatten t).length+xs.length≤(flatten t).length+(xs.length+1)) space
    obtain ⟨sound,rows,ch⟩:=ih less
    change Sound operations z.1 at sound
    change flatten z.1=_ at rows
    change z.2≤_ at ch
    have sub : (flatten z.1).length≤N := by rw [rows];split <;> simp [List.length_append] <;> omega
    let singleton:=some (tip operations x)
    have gs : Sound operations singleton := some_ok (.leaf x)
    have hz:=balance z.1 sound N sub
    have hl : height singleton=0 := rfl
    cases right
    · obtain ⟨g,f⟩ := cat_ok singleton z.1 gs sound
      have j:=join_charge singleton z.1
      change Sound operations (cat operations singleton z.1) ∧ flatten (cat operations singleton z.1)=(x::xs)++flatten t ∧
        z.2+joinCost singleton z.1≤(xs.length+1)*(Nat.clog 2 (N+1)+1)
      refine ⟨g,by rw [f,rows];rfl,?_⟩
      rw [hl,Nat.zero_max] at j
      rw [Nat.add_mul,one_mul];omega
    · obtain ⟨g,f⟩ := cat_ok z.1 singleton sound gs
      have j:=join_charge z.1 singleton
      change Sound operations (cat operations z.1 singleton) ∧ flatten (cat operations z.1 singleton)=flatten t++(x::xs).reverse ∧
        z.2+joinCost z.1 singleton≤(xs.length+1)*(Nat.clog 2 (N+1)+1)
      refine ⟨g,by rw [f,rows];simp [singleton,flatten,tip,Tree.contents,List.append_assoc],?_⟩
      rw [hl,Nat.max_zero] at j
      rw [Nat.add_mul,one_mul];omega


open DynApproxIdx.Main.MeasuredAnchorCatalogEdit DynApproxIdx.Main.LocalParseSplice
open DynApproxIdx.Main.AnchorPatchCoordinates DynApproxIdx.Main.AnchorCatalog
private abbrev W:=List ParseSymbol
private theorem empty_half (s : W) : halfLevel ∅ s=s := by
  induction s using halfLevel.induct ∅ with
  | case1 => rfl
  | case2 _ => rfl
  | case3 _ _ _ hit _ => simp at hit
  | case4 x y xs _ ih => rw [halfLevel]; simp [ih]

private theorem pass_spelling (op : FragmentPass) (s : W) :
    fragmentSpelling (op.apply s)=fragmentSpelling s := by
  cases op with
  | runs =>
    have eq := (shared_recompression_depth [s] 0).1 ∅
    simpa [FragmentPass.apply,nextForest,empty_half] using eq
  | half L =>
    change fragmentSpelling (halfLevel L s)=_
    induction s using halfLevel.induct L with
    | case1 => rfl
    | case2 _ => rfl
    | case3 x y xs hit ih =>
      rw [halfLevel,if_pos hit]
      simpa [fragmentSpelling,ParseSymbol.spell,List.append_assoc] using congrArg (fun t => x.spell++(y.spell++t)) ih
    | case4 x y xs miss ih =>
      rw [halfLevel,if_neg miss]
      exact congrArg (x.spell++·) ih


private theorem initial_spec (layers : List Layer) (nonempty : layers≠[]) (T : List ℕ) (o : Op) (valid : o.Valid T)
    (live : represents layers (T.map ParseSymbol.letter)) :
    let p:=initial layers o
    applies p (T.map ParseSymbol.letter) ((o.apply T).map ParseSymbol.letter) ∧ p.old.length≤1 ∧ p.new.length≤1 := by
  cases o with
  | qry κ P => exact ⟨⟨[],T.map ParseSymbol.letter,rfl,rfl,rfl⟩,by simp [initial],by simp [initial]⟩
  | ins i x =>
    change i≤ T.length at valid
    refine ⟨⟨(T.take i).map ParseSymbol.letter,(T.drop i).map ParseSymbol.letter,by simp [initial,valid],by simp [initial],by simp [initial,Op.apply]⟩,by simp [initial],by simp [initial]⟩
  | del i =>
    change i<T.length at valid
    cases layers with
    | nil => exact False.elim (nonempty rfl)
    | cons h tail =>
      obtain ⟨f,t⟩:=h
      obtain ⟨g,seq,_⟩:=live
      have suf:=(measured_parse_fragment_endpoints f t g i).2.2.2.2.2.1
      have orig : (MeasuredParseEndpoints.get ((divide (MeasuredParseEndpoints.ops f) t i).2)).first.toList=[ParseSymbol.letter T[i]] := by
        rw [suf,seq]
        change (((T.map ParseSymbol.letter).drop i).head?).toList=_
        rw [←List.map_drop,List.drop_eq_getElem_cons valid,List.map_cons];rfl
      simp only [initial,orig,List.length_singleton,List.length_nil,le_refl,Nat.zero_le,and_true]
      refine ⟨(T.take i).map ParseSymbol.letter,(T.drop (i+1)).map ParseSymbol.letter,by simp [valid.le],?_,?_⟩
      · have eq := List.take_append_drop i T
        rw [List.drop_eq_getElem_cons valid] at eq
        simpa only [List.map_append,List.map_cons,List.singleton_append,List.append_assoc] using congrArg (List.map ParseSymbol.letter) eq.symm
      · simp [Op.apply,List.eraseIdx_eq_take_drop_succ]

private theorem last_delta (ls : List Layer) (p : Patch) :
    (deltas ls p)[ls.length]?=some ((update ls p).2.old.length,(update ls p).2.new.length) := by
  induction ls generalizing p with
  | nil => rfl
  | cons pair ls ih => obtain ⟨f,t⟩:=pair;simpa [deltas,update] using ih (levelStep f t p).2

private theorem append_top (u : W) (p q : List FragmentPass) : topLayer u (p++q)=topLayer (topLayer u p) q := by
  induction p generalizing u with
  | nil => rfl
  | cons f p ih => exact ih (f.apply u)

private theorem decoded (u : W) : (runLevel u).map SubstringFringeView.decode=parseRuns u := by
  simp [runLevel,List.map_map,Function.comp_def,SubstringFringeView.decode]

private theorem replace_spec (tree : RowSeq) (first oldCount : ℕ) (new : List NumericRow)
    (ok : Sound operations tree) :
    let t:=replace tree first oldCount new
    let N:=(flatten tree).length
    let path:=Nat.clog 2 (N+new.length+1)+1
    Sound operations t.1 ∧ flatten t.1=(flatten tree).take first++new++((flatten tree).drop first).drop oldCount ∧
    t.2≤8*(Nat.clog 2 (N+1)+1)^2+(new.length+2)*path := by
  let N:=(flatten tree).length
  let path:=Nat.clog 2 (N+new.length+1)+1
  let ab:=divide operations tree first
  let cd:=divide operations ab.2 oldCount
  let z:=attach false none new
  let left:=cat operations ab.1 z.1
  obtain ⟨ag,bg,af,bf,ac⟩:=divide_cost tree first ok
  change Sound operations ab.1 at ag
  change Sound operations ab.2 at bg
  change flatten ab.1=_ at af
  change flatten ab.2=_ at bf
  obtain ⟨_,dg,_,df,dc⟩:=divide_cost ab.2 oldCount bg
  change Sound operations cd.2 at dg
  change flatten cd.2=_ at df
  have empty : Sound operations (none : RowSeq) := by simp [Sound]
  obtain ⟨zg,zf,zc⟩:=attach_ok false none new empty (N+new.length) (by simp [flatten])
  change Sound operations z.1 at zg
  have zf' : flatten z.1=new := by simpa [flatten,z] using zf
  change z.2≤ new.length*path at zc
  obtain ⟨lg,lf⟩:=cat_ok ab.1 z.1 ag zg
  change Sound operations left at lg
  change flatten left=_ at lf
  obtain ⟨out,shape⟩:=cat_ok left cd.2 lg dg
  refine ⟨out,?_,?_⟩
  · change flatten (cat operations left cd.2)=_
    rw [shape,lf,zf',af,df,bf]
  · have tBound:=balance tree ok N le_rfl
    have rBound:=balance ab.2 bg N (by rw [bf,List.length_drop];exact Nat.sub_le ..)
    have c1 : 4*(height tree+1)^2≤4*(Nat.clog 2 (N+1)+1)^2 := by gcongr
    have c2 : 4*(height ab.2+1)^2≤4*(Nat.clog 2 (N+1)+1)^2 := by gcongr
    have la : (flatten ab.1).length≤ N := by rw [af,List.length_take]; exact Nat.min_le_right .. 
    have lx : (flatten cd.2).length≤ N := by rw [df,bf];simp [N]
    have h1:=balance ab.1 ag (N+new.length) (by omega)
    have h2:=balance z.1 zg (N+new.length) (by rw [zf'];omega)
    have h3:=balance left lg (N+new.length) (by rw [lf,zf',List.length_append];omega)
    have h4:=balance cd.2 dg (N+new.length) (by omega)
    have j1 : joinCost ab.1 z.1≤ path := (join_charge ..).trans (Nat.add_le_add_right (max_le h1 h2) 1)
    have j2 : joinCost left cd.2≤ path := (join_charge ..).trans (Nat.add_le_add_right (max_le h3 h4) 1)
    change readSplit tree first+readSplit ab.2 oldCount+z.2+joinCost ab.1 z.1+joinCost left cd.2≤8*(Nat.clog 2 (N+1)+1)^2+(new.length+2)*path
    rw [Nat.add_mul]
    omega

private theorem top_spell (u : W) (p : List FragmentPass) : fragmentSpelling (topLayer u p)=fragmentSpelling u := by
  induction p generalizing u with
  | nil => rfl
  | cons f p ih => exact (ih (f.apply u)).trans (pass_spelling f u)

private theorem flat_patch (a b c d : List NumericRow) :
    (a++b++d).take a.length++c++((a++b++d).drop a.length).drop b.length=a++c++d := by simp [List.append_assoc]

private theorem letters_spell (T : List ℕ) : fragmentSpelling (T.map ParseSymbol.letter)=T := by
  induction T with
  | nil => rfl
  | cons x xs ih => exact congrArg (x::·) ih

set_option maxHeartbeats 1000000 in
theorem solution (T : List ℕ) (o : Op) (valid : o.Valid T) (layers : List Layer)
    (runTree : Seq ParseSymbol MeasuredParseEndpoints.Info)
    (live : represents (layers++[(.runs,runTree)]) (T.map ParseSymbol.letter))
    (tree : RowSeq) (width : ParseSymbol → ℕ) (alpha reach : ℕ) (ok : Sound operations tree)
    (source : flatten tree=(parseRuns (topLayer (T.map ParseSymbol.letter) (layers.map Prod.fst))).map packed)
    (widths : ∀ x,width x=x.spell.length) :
    let full:=layers++[(.runs,runTree)]
    let passes:=layers.map Prod.fst
    let u:=topLayer (T.map ParseSymbol.letter) passes
    let v:=topLayer ((o.apply T).map ParseSymbol.letter) passes
    let n:=(parseRuns u).length
    let maxRows:=2*layers.length+3
    let result:=step full o tree width alpha reach
    represents result.layers ((o.apply T).map ParseSymbol.letter) ∧ result.layers.map Prod.fst=full.map Prod.fst ∧
    Sound operations result.tree ∧ flatten result.tree=(parseRuns v).map packed ∧
    result.patch.old.length≤ maxRows ∧ result.patch.new.length≤ maxRows ∧
    (∃ head tail : List Entry, catalog u alpha reach=head++result.removed.map (Span.entry T)++tail ∧
      catalog v alpha reach=head++result.inserted.map (Span.entry (o.apply T))++tail) ∧
    result.removed.length≤(maxRows+2*reach)*(2*(alpha+1)) ∧ result.inserted.length≤(maxRows+2*reach)*(2*(alpha+1)) ∧
    result.oldCost≤(maxRows+2*reach)*(3*(height tree+1)) ∧ result.newCost≤(maxRows+2*reach)*(3*(height result.tree+1)) ∧
    result.indexCost≤8*(Nat.clog 2 (n+1)+1)^2+(maxRows+2)*(Nat.clog 2 (n+maxRows+1)+1) := by
  intro full passes u v n limit result
  let p:=initial full o
  let q:=(update full p).2
  obtain ⟨ap,smallOld,smallNew⟩:=initial_spec full (by simp [full]) T o valid live
  change p.old.length≤1 at smallOld
  change p.new.length≤1 at smallNew
  have good:=measured_recompression_edit full (T.map ParseSymbol.letter) ((o.apply T).map ParseSymbol.letter) p live ap
  obtain ⟨maps,rep,change,len,up⟩:=good
  have inf : full.length<(deltas full p).length := by omega
  obtain ⟨hOld,hNew⟩:=up full.length inf
  have last:=last_delta full p
  rw [List.getElem?_eq_getElem inf] at last
  have exactLast:=Option.some.inj last
  rw [exactLast] at hOld hNew
  change q.old.length≤ p.old.length+2*full.length at hOld
  change q.new.length≤ p.new.length+2*full.length at hNew
  have lenFull : full.length=layers.length+1 := by simp [full]
  have qo : q.old.length≤ limit := by dsimp [limit];omega
  have qn : q.new.length≤ limit := by dsimp [limit];omega
  have fullPass : full.map Prod.fst=passes++[.runs] := by simp [full,passes]
  rw [fullPass,append_top,append_top] at change
  change applies q (runLevel u) (runLevel v) at change
  obtain ⟨a,b,position,s0,s1⟩:=change
  let pre:=a.map SubstringFringeView.decode
  let suf:=b.map SubstringFringeView.decode
  let old:=q.old.map SubstringFringeView.decode
  let new:=q.new.map SubstringFringeView.decode
  have pu : parseRuns u=pre++old++suf := by simpa only [decoded,List.map_append] using congrArg (List.map SubstringFringeView.decode) s0
  have pv : parseRuns v=pre++new++suf := by simpa only [decoded,List.map_append] using congrArg (List.map SubstringFringeView.decode) s1
  have psize : (pre.map packed).length=q.start := by simpa [pre] using position
  have osize : (old.map packed).length=q.old.length := by simp [old]
  have nsize : (new.map packed).length=q.new.length := by simp [new]
  let fresh:=q.new.map (fun x=>encodeRow width (SubstringFringeView.decode x))
  have enc : fresh=new.map packed := by simp [fresh,new,encodeRow,packed,widths,List.map_map,Function.comp_def]
  let t:=replace tree q.start q.old.length fresh
  obtain ⟨tg,tf,tc⟩:=replace_spec tree q.start q.old.length fresh ok
  change Sound operations t.1 at tg
  change flatten t.1=_ at tf
  change flatten tree=(parseRuns u).map packed at source
  have nr : flatten t.1=(parseRuns v).map packed := by
    rw [source,pu,List.map_append,List.map_append,←psize,←osize,enc,flat_patch] at tf
    simpa only [pv,List.map_append] using tf
  have realPatch : ∃ (l c d r : Rows), l.length=q.start ∧ c.length=q.old.length ∧ d.length=q.new.length ∧
      parseRuns u=l++c++r ∧ parseRuns v=l++d++r :=
    ⟨pre,old,new,suf,by simpa [pre] using position,by simp [old],by simp [new],pu,pv⟩
  obtain ⟨prefixEntries,suffixEntries,entries0,entries1,sz0,sz1,c0,c1⟩:=
    indexed_anchor_patch_coordinates alpha reach u v tree t.1 ok tg source nr q.start q.old.length q.new.length realPatch
  have sw0 : fragmentSpelling u=T := (top_spell _ _).trans (letters_spell T)
  have sw1 : fragmentSpelling v=o.apply T := (top_spell _ _).trans (letters_spell (o.apply T))
  rw [sw0] at entries0
  rw [sw1] at entries1
  refine ⟨rep,maps,tg,nr,qo,qn,⟨prefixEntries,suffixEntries,entries0,entries1⟩,
    sz0.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right qo _)),sz1.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right qn _)),
    c0.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right qo _)),c1.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right qn _)),?_⟩
  change t.2≤_
  have N : (flatten tree).length=n := by simp [source,n]
  have nlen : fresh.length=q.new.length := by simp [fresh]
  change t.2≤_ at tc
  rw [N,nlen] at tc
  apply tc.trans
  gcongr
