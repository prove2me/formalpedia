-- Prove2me | solution 1 for P06_OverlapCutsetRepair
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T22:34:23.951795+00:00
-- url     : https://prove2.me/submissions/fb522318-67d5-4f6e-95b8-1c3cbd11d473

import Definitions.hex_b8.hex_3b.Def_P06_OverlapCutsetRepairModel

noncomputable section
namespace CutsetIPS
open MvPolynomial
variable {n m : Nat} {F : CNF n m} {T : Finset (Fin n)} {U : Set (Node n m)}
  {g f : Node n m} {s w k d e : Nat} {v : Fin n → P n} {i : Fin n} {a : Bool}
  {p q u y : P n} {r l : Cert n m} {S B : Set (Cert n m)}

def run (F : CNF n m) (v : Fin n → P n) (g : Node n m) :=
  bind₁ (fun j => body v (F j)) g.val

def Simple (v : Fin n → P n) := ∀ j, v j = X j ∨ v j = 0 ∨ v j = 1

def fix (v : Fin n → P n) (i : Fin n) (a : Bool) (j : Fin n) : P n :=
  if j = i then (if a then 1 else 0) else v j

def ind (i : Fin n) (a : Bool) : P n := if a then X i else 1+X i

theorem evalRun (F : CNF n m) (v : Fin n → P n) (g : Node n m) :
    run F v g = bind₁ v (bind₁ (native F) g.val) := by
  rw [run, bind₁_bind₁]
  apply congrArg (fun a => bind₁ a g.val)
  funext j
  unfold native body
  rw [map_list_prod, List.map_map]
  have he : (bind₁ v) ∘ factor X = factor v := by
    funext b; simp [factor,apply_ite]
  rw [he]

theorem leafDeg (hv : Simple v) (hc : ∀ i ∈ T, v i = 0 ∨ v i = 1)
    (ls : List (Lit n)) (hl : ls.Pairwise (fun l r => l.1 = r.1 → l.1 ∈ T)) (j : Fin n) :
    (body v ls).degreeOf j ≤ if j ∈ ls.map Prod.fst ∧ j ∉ T then 1 else 0 := by
  induction ls with
  | nil => simp [body]
  | cons b ls ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hl
    have htail := ih ht
    have hvar : (v b.1).degreeOf j ≤ if j = b.1 ∧ j ∉ T then 1 else 0 := by
      by_cases he : b.1 ∈ T
      · rcases hc _ he with h | h <;> simp [h]
      · rcases hv b.1 with h | h | h
        · rw [h, degreeOf_X]; by_cases hj : j = b.1 <;> simp [hj,he]
        · simp [h]
        · simp [h]
    have hb : (factor v b).degreeOf j ≤ if j = b.1 ∧ j ∉ T then 1 else 0 := by
      unfold factor; split
      · exact (degreeOf_add_le _ _ _).trans (max_le (by simp) hvar)
      · exact hvar
    have hno : j = b.1 → j ∈ ls.map Prod.fst → j ∈ T := by
      rintro rfl' hj
      obtain ⟨a,ha,e⟩ := List.mem_map.mp hj
      rw [rfl']; exact hh a ha (rfl'.symm.trans e.symm)
    change (factor v b * body v ls).degreeOf j ≤ _
    apply (degreeOf_mul_le _ _ _).trans
    simp only [List.map_cons,List.mem_cons]
    grind only

def Multi (F : CNF n m) (v : Fin n → P n) (T : Finset (Fin n)) (g : Node n m) :=
  ∀ i, (run F v g).degreeOf i ≤ if i ∈ g.support ∧ i ∉ T then 1 else 0

theorem multi (h : DAG F T s U) (hl : LeafCover F T) (hv : Simple v)
    (hc : ∀ i ∈ T, v i = 0 ∨ v i = 1) : ∀ g ∈ U, Multi F v T g := by
  induction h with
  | inputs =>
    intro g hg i
    rcases hg with rfl | rfl | ⟨j,rfl⟩
    · simp [run,zeroNode]
    · simp [run,oneNode]
    · simpa only [run,leaf,bind₁_X_right,List.mem_toFinset] using leafDeg hv hc (F j) (hl j) i
  | @add s U g f _ hg hf ih =>
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · intro i
      have h1 := ih g hg i
      have h2 := ih f hf i
      change (run F v (plus g f)).degreeOf i ≤ _
      rw [show run F v (plus g f) = run F v g + run F v f from map_add _ _ _]
      apply (degreeOf_add_le _ _ _).trans
      simp only [plus, Finset.mem_union]
      apply max_le <;> grind only
    exact ih p hp
  | @mul s U g f _ hg hf hcut ih =>
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · intro i
      have h1 := ih g hg i
      have h2 := ih f hf i
      have ho : i ∈ g.support → i ∈ f.support → i ∈ T :=
        fun a b => hcut (Finset.mem_inter.mpr ⟨a,b⟩)
      rw [show run F v (times g f) = run F v g * run F v f from map_mul _ _ _]
      apply (degreeOf_mul_le _ _ _).trans
      simp only [times, Finset.mem_union]
      grind only
    exact ih p hp

theorem closedRun (h : DAG F T s U) (hg : g ∈ U) (hl : LeafCover F T) (hv : Simple v)
    (hc : ∀ i ∈ T, v i = 0 ∨ v i = 1)
    (cube : ∀ b : Fin n → K, aeval b (bind₁ (native F) g.val) = 1) : run F v g = 1 := by
  have hz : run F v g + 1 = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ => Finset.univ)
    · intro i
      have hm := multi h hl hv hc g hg i
      have hd : (run F v g + 1).degreeOf i ≤ 1 :=
        (degreeOf_add_le _ _ _).trans (max_le (by split at hm <;> omega) (by simp))
      simpa [K] using hd
    · intro b _
      rw [map_add,map_one,← aeval_eq_eval,evalRun,aeval_bind₁,cube,CharTwo.add_self_eq_zero]
  exact add_right_cancel (hz.trans (CharTwo.add_self_eq_zero 1).symm)

theorem Built.free (h : Built k S) : (0 : Cert n m) ∈ S ∧ 1 ∈ S ∧ ∀ b, X b ∈ S := by
  induction h with
  | inputs => exact ⟨Or.inl rfl,Or.inr (Or.inl rfl),fun b => Or.inr (Or.inr ⟨b,rfl⟩)⟩
  | add _ _ _ ih | mul _ _ _ ih =>
    exact ⟨Set.mem_insert_of_mem _ ih.1,Set.mem_insert_of_mem _ ih.2.1,
      fun j => Set.mem_insert_of_mem _ (ih.2.2 j)⟩
  | join _ _ ih _ => exact ⟨Or.inl ih.1,Or.inl ih.2.1,fun j => Or.inl (ih.2.2 j)⟩
  | pad _ _ ih => exact ih

theorem rawSub (F : CNF n m) (p : P n) : spec F (raw p) = p := by
  rw [spec,sub,raw,bind₁_rename]
  change bind₁ X p = p
  rw [bind₁_X_left]; rfl

theorem Linear.zeroSub (h : Linear r) : sub 0 0 r = 0 := by
  induction h with
  | zero => simp
  | slot j => simp [sub,z]
  | plus _ _ ih ig => rw [map_add,ih,ig,zero_add]
  | times _ _ ih => rw [map_mul,ih,mul_zero]

theorem rawDeg (p : P n) : (raw p : Cert n m).totalDegree ≤ p.totalDegree :=
  totalDegree_rename_le _ _

structure Diff (F : CNF n m) (i : Fin n) (a : Bool) (d : Nat) (p q : P n) (r : Cert n m) : Prop where
  dp : p.totalDegree ≤ d
  dq : q.totalDegree ≤ d
  dr : r.totalDegree ≤ d
  lin : Linear r
  eq : spec F r = ind i a * (p+q)

theorem Diff.plus (h : Diff F i a d p q r) (g : Diff F i a e u y l) :
    Diff F i a (max d e) (p+u) (q+y) (r+l) := by
  refine ⟨(totalDegree_add _ _).trans (max_le_max h.dp g.dp),
    (totalDegree_add _ _).trans (max_le_max h.dq g.dq),
    (totalDegree_add _ _).trans (max_le_max h.dr g.dr),.plus h.lin g.lin,?_⟩
  rw [map_add,h.eq,g.eq]; ring

theorem Diff.times (h : Diff F i a d p q r) (g : Diff F i a e u y l) :
    Diff F i a (d+e) (p*u) (q*y) (raw y * r + raw p * l) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add h.dp g.dp),
    (totalDegree_mul _ _).trans (Nat.add_le_add h.dq g.dq),?_,
    .plus (.times _ h.lin) (.times _ g.lin),?_⟩
  · apply (totalDegree_add _ _).trans
    apply max_le
    · rw [Nat.add_comm]; exact (totalDegree_mul _ _).trans (Nat.add_le_add ((rawDeg _).trans g.dq) h.dr)
    · exact (totalDegree_mul _ _).trans (Nat.add_le_add ((rawDeg _).trans h.dp) g.dr)
  · rw [map_add,map_mul,map_mul,rawSub,rawSub,h.eq,g.eq]
    rw [show y * (ind i a * (p+q)) + p * (ind i a * (u+y)) =
        ind i a * (p*u + q*y) + (p*y*ind i a + p*y*ind i a) by ring,
        CharTwo.add_self_eq_zero,add_zero]

def Wire (F : CNF n m) (i : Fin n) (a : Bool) (d : Nat) (p q : P n) (S : Set (Cert n m)) :=
  raw p ∈ S ∧ raw q ∈ S ∧ ∃ r ∈ S, Diff F i a d p q r

theorem Wire.mono (h : Wire F i a d p q S) (hs : S ⊆ B) : Wire F i a d p q B := by
  obtain ⟨hp,hq,r,hr,h⟩ := h
  exact ⟨hs hp,hs hq,r,hs hr,h⟩

theorem Wire.bound (h : Wire F i a d p q S) (hd : d ≤ e) : Wire F i a e p q S := by
  obtain ⟨hp,hq,r,hr,h⟩ := h
  exact ⟨hp,hq,r,hr,⟨h.dp.trans hd,h.dq.trans hd,h.dr.trans hd,h.lin,h.eq⟩⟩

theorem Wire.same (hs : Built k S) (hp : raw p ∈ S) (hd : p.totalDegree ≤ d) :
    Wire F i a d p p S := by
  exact ⟨hp,hp,0,hs.free.1,⟨hd,hd,by simp,.zero,by rw [map_zero,CharTwo.add_self_eq_zero,mul_zero]⟩⟩

theorem Wire.one (F : CNF n m) (i : Fin n) (a : Bool) (hs : Built k S) : Wire F i a 0 1 1 S :=
  Wire.same hs (by simpa [raw] using hs.free.2.1) (by simp)

theorem Wire.add (h : Wire F i a d p q S) (g : Wire F i a e u y S) (hs : Built k S) :
    ∃ t, Built (k+3) t ∧ S ⊆ t ∧ Wire F i a (max d e) (p+u) (q+y) t := by
  obtain ⟨hp,hq,r,hr,h⟩ := h
  obtain ⟨hu,hy,l,hl,g⟩ := g
  have h1 := hs.add hp hu
  have h2 := h1.add (Set.mem_insert_of_mem _ hq) (Set.mem_insert_of_mem _ hy)
  have h3 := h2.add (p:=r) (q:=l) (by simp [hr]) (by simp [hl])
  refine ⟨_,h3,by intro b hb; simp [hb],?_,?_,_,Set.mem_insert _ _,h.plus g⟩ <;> simp [raw]

theorem Wire.mul (h : Wire F i a d p q S) (g : Wire F i a e u y S) (hs : Built k S) :
    ∃ t, Built (k+5) t ∧ S ⊆ t ∧ Wire F i a (d+e) (p*u) (q*y) t := by
  obtain ⟨hp,hq,r,hr,h⟩ := h
  obtain ⟨hu,hy,l,hl,g⟩ := g
  have h1 := hs.mul hp hu
  have h2 := h1.mul (Set.mem_insert_of_mem _ hq) (Set.mem_insert_of_mem _ hy)
  have h3 := h2.mul (p:=raw y) (q:=r) (by simp [hy]) (by simp [hr])
  have h4 := h3.mul (p:=raw p) (q:=l) (by simp [hp]) (by simp [hl])
  have h5 := h4.add (p:=raw y * r) (q:=raw p * l) (by simp) (by simp)
  refine ⟨_,h5,by intro b hb; simp [hb],?_,?_,_,Set.mem_insert _ _,h.times g⟩ <;> simp [raw]

theorem inputVar (F : CNF n m) (hv : Simple v) (hi : v i = X i) (a : Bool)
    (hs : Built k S) (j : Fin n) : Wire F i a 1 (v j) (fix v i a j) S := by
  by_cases hj : j = i
  · subst j
    rw [hi,fix,if_pos rfl]
    refine ⟨by simp [raw]; exact hs.free.2.2 _,?_,z i,hs.free.2.2 _,
      ⟨by simp,?_,by simp [z],.slot i,?_⟩⟩
    · cases a <;> simp [raw,hs.free.1,hs.free.2.1]
    · cases a <;> simp
    · cases a <;> simp [spec,sub,z,bit,ind] <;> ring
  · rw [fix,if_neg hj]
    rcases hv j with he | he | he <;> rw [he] <;>
      apply Wire.same hs <;> simp [raw,hs.free.1,hs.free.2.1,hs.free.2.2]

theorem clause (F : CNF n m) (hv : Simple v) (hi : v i = X i) (a : Bool) (ls : List (Lit n)) :
    ∃ t, Built (8*ls.length) t ∧ Wire F i a ls.length (body v ls) (body (fix v i a) ls) t := by
  induction ls with
  | nil =>
    simp only [body,List.map_nil,List.prod_nil,List.length_nil,mul_zero]
    exact ⟨_,.inputs,Wire.one F i a .inputs⟩
  | cons b ls ih =>
    obtain ⟨s,hs,ht⟩ := ih
    have hb : ∃ t, Built (8*ls.length+3) t ∧ s ⊆ t ∧
        Wire F i a 1 (factor v b) (factor (fix v i a) b) t := by
      have hx := inputVar F hv hi a hs b.1
      unfold factor
      split
      · exact (Wire.one F i a hs).add hx hs
      · exact ⟨s,hs.pad (by omega),Set.Subset.rfl,hx⟩
    obtain ⟨t,ht',hst,hb⟩ := hb
    obtain ⟨u,hu,_,hw⟩ := hb.mul (ht.mono hst) ht'
    rw [Nat.add_comm 1] at hw
    rw [List.length_cons]
    exact ⟨u,hu.pad (by omega),hw⟩

def Tracked (F : CNF n m) (v : Fin n → P n) (i : Fin n) (a : Bool) (w : Nat)
    (g : Node n m) (S : Set (Cert n m)) :=
  Wire F i a (w*g.degree) (run F v g) (run F (fix v i a) g) S

theorem bank (hw : ∀ j, (F j).length ≤ w) (hv : Simple v) (hi : v i = X i) (a : Bool) :
    ∃ S, Built (8*m*w) S ∧ ∀ j, Tracked F v i a w (leaf F j) S := by
  suffices ∀ J : Finset (Fin m), ∃ S, Built (8*J.card*w) S ∧
      ∀ j ∈ J, Tracked F v i a w (leaf F j) S by
    simpa using this Finset.univ
  intro J
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,mul_zero,zero_mul]
    exact ⟨_,.inputs,by simp⟩
  | @insert j J hj ih =>
    obtain ⟨S,hs,hj'⟩ := ih
    obtain ⟨B,hb,hq⟩ := clause F hv hi a (F j)
    have hc := hs.join hb
    rw [Finset.card_insert_of_notMem hj]
    refine ⟨_,hc.pad ?_,?_⟩
    · have := hw j; rw [Nat.mul_succ,Nat.add_mul]; omega
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hm
    · simp only [Tracked,run,leaf,mul_one,bind₁_X_right]
      exact (hq.bound (hw _)).mono (fun _ h => Or.inr h)
    · exact Wire.mono (hj' l hm) (fun _ h => Or.inl h)

theorem compile (h : DAG F T s U) (hw : ∀ j, (F j).length ≤ w) (hv : Simple v)
    (hi : v i = X i) (a : Bool) :
    ∃ S, Built (8*m*w + 5*s) S ∧ ∀ g ∈ U, Tracked F v i a w g S := by
  induction h with
  | inputs =>
    obtain ⟨S,hs,hj⟩ := bank hw hv hi a
    refine ⟨S,by simpa using hs,?_⟩
    intro g hg
    rcases hg with rfl | rfl | ⟨j,rfl⟩
    · simp only [Tracked,run,zeroNode,map_zero]
      exact Wire.same hs (by simpa [raw] using hs.free.1) (by simp)
    · simp only [Tracked,run,oneNode,map_one,mul_zero]
      exact Wire.one _ _ _ hs
    · exact hj j
  | @add s U g f _ hg hf ih =>
    obtain ⟨S,hs,ha⟩ := ih
    obtain ⟨B,hb,hsub,hb'⟩ := Wire.add (ha _ hg) (ha _ hf) hs
    refine ⟨B,hb.pad (by omega),?_⟩
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hm
    · simp only [Tracked,run,plus,map_add]
      exact hb'.bound (max_le (Nat.mul_le_mul_left _ (le_max_left _ _))
        (Nat.mul_le_mul_left _ (le_max_right _ _)))
    · exact Wire.mono (ha p hm) hsub
  | @mul s U g f _ hg hf _ ih =>
    obtain ⟨S,hs,ha⟩ := ih
    obtain ⟨B,hb,hsub,hb'⟩ := Wire.mul (ha _ hg) (ha _ hf) hs
    refine ⟨B,hb.pad (by omega),?_⟩
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hm
    · simp only [Tracked,run,times,map_mul,Nat.mul_add]
      exact hb'
    · exact Wire.mono (ha p hm) hsub

theorem sourceDag (h : DAG F T s U) :
    ∃ S, Built s S ∧ ∀ g ∈ U, (source g.val : Cert n m) ∈ S ∧ g.val.totalDegree ≤ g.degree := by
  induction h with
  | inputs =>
    refine ⟨_,.inputs,?_⟩
    intro g hg
    rcases hg with rfl | rfl | ⟨j,rfl⟩
    · exact ⟨Or.inl (by simp [source,zeroNode]),by simp [zeroNode]⟩
    · exact ⟨Or.inr (Or.inl (by simp [source,oneNode])),by simp [oneNode]⟩
    · exact ⟨Or.inr (Or.inr ⟨_,rename_X _ _⟩),by simp [leaf]⟩
  | @add s U g f _ hg hf ih =>
    obtain ⟨S,hs,ha⟩ := ih
    obtain ⟨gp,gd⟩ := ha g hg
    obtain ⟨fp,fd⟩ := ha f hf
    refine ⟨_,hs.add gp fp,?_⟩
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hm
    · exact ⟨by simp [source,plus],(totalDegree_add _ _).trans (max_le_max gd fd)⟩
    · exact ⟨Set.mem_insert_of_mem _ (ha p hm).1,(ha p hm).2⟩
  | @mul s U g f _ hg hf _ ih =>
    obtain ⟨S,hs,ha⟩ := ih
    obtain ⟨gp,gd⟩ := ha g hg
    obtain ⟨fp,fd⟩ := ha f hf
    refine ⟨_,hs.mul gp fp,?_⟩
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hm
    · exact ⟨by simp [source,times],(totalDegree_mul _ _).trans (Nat.add_le_add gd fd)⟩
    · exact ⟨Set.mem_insert_of_mem _ (ha p hm).1,(ha p hm).2⟩

def cost (s m w t : Nat) := (2^t - 1) * (10*s + 16*m*w + 7)

theorem costStep (s m w t : Nat) :
    (8*m*w + 5*s + cost s m w t + 3) + (8*m*w + 5*s + cost s m w t + 3) + 1 =
      cost s m w (t+1) := by
  have he : 2^(t+1) - 1 = 2*(2^t-1)+1 := by
    have := Nat.pow_pos (n:=t) (a:=2) (by decide)
    rw [pow_succ]; omega
  unfold cost
  rw [he]
  ring

def Patch (F : CNF n m) (p : P n) (d k : Nat) : Prop :=
  ∃ S r, Built k S ∧ r ∈ S ∧ Linear r ∧ (r = 0 ∨ r.totalDegree < d) ∧ spec F r = p + 1

theorem branch (h : DAG F T s U) (hg : g ∈ U) (hw : ∀ j, (F j).length ≤ w)
    (hv : Simple v) (hi : v i = X i) (a : Bool) (t : Nat)
    (hp : Patch F (run F (fix v i a) g) (t + w*g.degree) (cost s m w t)) :
    ∃ S r, Built (8*m*w+5*s+cost s m w t+3) S ∧ r ∈ S ∧ Linear r ∧
      r.totalDegree ≤ t+w*g.degree ∧ spec F r = ind i a * (run F v g + 1) := by
  obtain ⟨S,hs,hg'⟩ := compile h hw hv hi a
  obtain ⟨_,_,r,hr,hdr⟩ := hg' g hg
  obtain ⟨B,l,hb,hl,hlin,hd,he⟩ := hp
  have hu := hs.join hb
  have hj := hu.add hu.free.2.1 (hu.free.2.2 (.inl i))
  have hind : raw (ind i a) ∈ insert (1 + (X (.inl i) : Cert n m)) (S ∪ B) := by
    cases a
    · simp [raw,ind]
    · simp only [ind,if_true,raw,rename_X]; exact hj.free.2.2 _
  have hm := hj.mul hind (Set.mem_insert_of_mem _ (Or.inr hl))
  have ha := hm.add (p:=r) (by simp [hr]) (Set.mem_insert _ _)
  refine ⟨_,_,ha,Set.mem_insert _ _,.plus hdr.lin (.times _ hlin),?_,?_⟩
  · apply (totalDegree_add _ _).trans
    refine max_le (hdr.dr.trans (Nat.le_add_left _ _)) ?_
    rcases hd with hzero | hlt
    · simp [hzero]
    have hid : (ind i a).totalDegree ≤ 1 := by
      cases a
      · exact (totalDegree_add _ _).trans (by simp)
      · simp [ind]
    have hx := (rawDeg (m:=m) _).trans hid
    apply (totalDegree_mul _ _).trans; omega
  · rw [map_add,map_mul,rawSub,hdr.eq,he,← mul_add,add_assoc,
      ← add_assoc (run F (fix v i a) g),CharTwo.add_self_eq_zero,zero_add]

theorem repair (h : DAG F T s U) (hg : g ∈ U) (hw : ∀ j, (F j).length ≤ w)
    (hl : LeafCover F T) (cube : ∀ b : Fin n → K, aeval b (bind₁ (native F) g.val) = 1)
    (J : Finset (Fin n)) (hv : Simple v) (hu : ∀ i ∈ J, v i = X i)
    (hc : ∀ i ∈ T, i ∉ J → v i = 0 ∨ v i = 1) :
    Patch F (run F v g) (J.card + w*g.degree) (cost s m w J.card) := by
  induction J using Finset.induction_on generalizing v with
  | empty =>
    have he := closedRun h hg hl hv (fun i h => hc i h (by simp)) cube
    simp only [Finset.card_empty,cost,pow_zero,Nat.sub_self,zero_mul]
    exact ⟨_,0,.inputs,Or.inl rfl,.zero,Or.inl rfl,by rw [he,map_zero,CharTwo.add_self_eq_zero]⟩
  | @insert i J hn ih =>
    have hh (a : Bool) : Patch F (run F (fix v i a) g) (J.card + w*g.degree) (cost s m w J.card) := by
      apply ih
      · intro j; unfold fix; split
        · cases a <;> simp
        · exact hv j
      · intro j hj
        have hji : j ≠ i := fun e => hn (e ▸ hj)
        rw [fix,if_neg hji]
        exact hu j (Finset.mem_insert_of_mem hj)
      · intro j hj hnj
        unfold fix
        split
        · cases a <;> simp
        · exact hc j hj (by simp_all only [Finset.mem_insert,not_false_eq_true,or_self])
    have hi := hu i (by simp)
    obtain ⟨S,r,hs,hr,rl,rd,re⟩ := branch h hg hw hv hi false J.card (hh false)
    obtain ⟨B,l,hb,hl',ll,ld,le⟩ := branch h hg hw hv hi true J.card (hh true)
    have ha := (hs.join hb).add (Or.inl hr) (Or.inr hl')
    rw [costStep] at ha
    rw [Finset.card_insert_of_notMem hn]
    refine ⟨_,_,ha,Set.mem_insert _ _,.plus rl ll,Or.inr ?_,?_⟩
    · have hd := (totalDegree_add _ _).trans (max_le rd ld); omega
    · rw [map_add,re,le,← add_mul]
      simp only [ind, Bool.false_eq_true,if_false,if_true,add_assoc,
        CharTwo.add_self_eq_zero,add_zero,one_mul]

end CutsetIPS

open CutsetIPS MvPolynomial

theorem solution {n m : Nat} (F : CNF n m) (T : Finset (Fin n)) (g : Node n m) (s w : Nat)
    (hc : ∃ U, DAG F T s U ∧ g ∈ U) (hw : ∀ j, (F j).length ≤ w) (hl : LeafCover F T)
    (hz : bind₁ (0 : Fin m → P n) g.val = 0)
    (cube : ∀ b : Fin n → K, aeval b (bind₁ (native F) g.val) = 1) :
    CutsetIPS.Statement F T g s w := by
  obtain ⟨U,h,hg⟩ := hc
  obtain ⟨B,hb,ha⟩ := sourceDag h
  obtain ⟨hp,hd⟩ := ha g hg
  have he : spec F (source g.val) = run F X g := by
    rw [spec,sub,source,bind₁_rename]; rfl
  have hz' : sub 0 0 (source g.val : Cert n m) = 0 := by
    rw [sub,source,bind₁_rename]; exact hz
  by_cases ht : T = ∅
  · subst T
    have hone : run F X g = 1 := closedRun h hg hl (fun _ => Or.inl rfl) (by simp) cube
    refine ⟨0,.zero,map_zero _,by rw [add_zero,hz'],by rw [add_zero,he,hone],by simp,?_,B,
      by simpa [budget] using hb,by simpa using hp⟩
    rw [add_zero]
    exact (totalDegree_rename_le _ _).trans (hd.trans (le_max_left _ _))
  obtain ⟨S,r,hs,hr,rl,rd,re⟩ := repair h hg hw hl cube T
    (v:=X) (fun _ => Or.inl rfl) (fun _ _ => rfl) (fun _ ht hn => (hn ht).elim)
  have hrd : r.totalDegree ≤ T.card + w*g.degree - 1 := by
    rcases rd with he | he
    · simp [he]
    · omega
  refine ⟨r,rl,rl.zeroSub,?_,?_,hrd,?_,?_⟩
  · rw [map_add,rl.zeroSub,add_zero,hz']
  · rw [map_add,re,he,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  · exact (totalDegree_add _ _).trans (max_le_max ((totalDegree_rename_le _ _).trans hd) hrd)
  · have hc' := (hb.join hs).add (Or.inl hp) (Or.inr hr)
    refine ⟨_,hc'.pad ?_,Set.mem_insert _ _⟩
    have hpos : 1 < (2:Nat)^T.card := one_lt_pow₀ (by decide)
      (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr ht))
    unfold budget cost
    rw [show 10*s+16*m*w+8 = (10*s+16*m*w+7)+1 by omega,
      Nat.mul_add (2^T.card-1) (10*s+16*m*w+7) 1, Nat.mul_one]
    omega

#print axioms solution
