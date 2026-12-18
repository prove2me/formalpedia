-- Prove2me | solution 1 for OptCorrEqEFG.proposition_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:11:08.559998+00:00
-- url     : https://prove2.me/submissions/1cfa34b7-d8d5-464b-ba15-6a31d4415dd8

import Theorems.hex_f8.hex_f0.Thm_OptCorrEqEFG_proposition_6
import Definitions.hex_9e.hex_e4.Def_OptCorrEqEFG_Sys
import Definitions.hex_28.hex_45.Def_OptCorrEqEFG_CorrEq
open Classical
open OptCorrEqEFG OptCorrEqEFG.EFG
variable {V : Type} [Fintype V] [DecidableEq V] (G : EFG V)

private theorem path_succ (hg : G.WellFormed) {w u : V} {l} (e : G.inEdge w = some (u,l)) :
    G.path w = G.path u ++ [(u,l)] := by
  classical
  obtain ⟨r,hr⟩ := hg.acyclic
  let below (v : V) := Finset.univ.filter (fun z => r z < r v)
  have smaller {x y : V} (h : r x < r y) : (below x).card < (below y).card := by
    apply Finset.card_lt_card
    have sub : below x ⊆ below y := fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hz).2 : r z < r x).trans h⟩
    apply (Finset.ssubset_iff_of_subset sub).2
    exact ⟨x,by simp [below,h],by simp [below]⟩
  have stable (k : ℕ) (v : V) (hk : (below v).card ≤ k) :
      G.pathAux (k+1) v = G.pathAux k v := by
    induction k generalizing v with
    | zero =>
      cases he : G.inEdge v with
      | none => simp [pathAux,he]
      | some pl => obtain ⟨p,b⟩ := pl; have := smaller (hr v p b he); omega
    | succ k ih =>
      cases he : G.inEdge v with
      | none => simp [pathAux,he]
      | some pl =>
        obtain ⟨p,b⟩ := pl
        have h := smaller (hr v p b he)
        simpa only [pathAux,he,List.append_cancel_right_eq] using
          congrArg (fun t => t ++ [(p,b)]) (ih p (by omega))
  unfold path
  rw [← stable (Fintype.card V) w (Finset.card_le_univ _)]
  simp only [pathAux,e]

private theorem root_path {w : V} (e : G.inEdge w = none) : G.path w = [] := by
  unfold path
  cases Fintype.card V <;> simp [pathAux,e]


private def lab (i : Fin G.n) (e : V × (ℚ ⊕ ℕ)) : Option (ℕ × ℕ) :=
  match G.kind e.1, e.2 with
  | .player j I, .inr a => if j = i then some (I,a) else none
  | _, _ => none

private theorem hist_step (hg : G.WellFormed) (i : Fin G.n) {w v : V} {l}
    (he : G.inEdge w = some (v,l)) :
    G.hist i w = G.hist i v ++ (lab G i (v,l)).toList := by
  change (G.path w).filterMap (lab G i) = _;rw [path_succ G hg he]
  rw [List.filterMap_append]; congr 1

private theorem at_info (hp : G.PerfectRecall) (i) (I) (v : V) (h : G.InInfo i I v) :
    G.infoHist i I = G.hist i v := by
  unfold infoHist
  split
  next he => exact hp i I _ _ (Classical.choose_spec he) h
  next he => exact (he ⟨v,h⟩).elim

private theorem hist_entry (hg : G.WellFormed) (hp : G.PerfectRecall) (i) (I a : ℕ) (v : V)
    (hm : (I,a) ∈ G.hist i v) : (G.infoHist i I ++ [(I,a)]) <+: G.hist i v := by
  obtain ⟨r,hr⟩ := hg.acyclic
  induction v using (measure r).wf.induction with
  | h v ih =>
    cases he : G.inEdge v with
    | none => simp [hist,root_path G he] at hm
    | some pl =>
      obtain ⟨u,l⟩ := pl
      rw [hist_step G hg i he] at hm ⊢
      rcases List.mem_append.mp hm with hm|hm
      · exact (ih u (hr _ _ _ he) hm).trans (List.prefix_append ..)
      · cases hk : G.kind u <;> cases l <;> simp [lab,hk] at hm ⊢
        obtain ⟨rfl,rfl,rfl⟩ := hm
        simp [at_info G hp _ _ u hk]
private theorem no_self (hg : G.WellFormed) (hp : G.PerfectRecall) (i) (I a : ℕ) :
    (I,a) ∉ G.infoHist i I := by
  intro hm
  unfold infoHist at hm
  split at hm
  next he =>
    have pref := hist_entry G hg hp i I a _ hm
    rw [at_info G hp _ _ _ (Classical.choose_spec he)] at pref
    have := pref.length_le; simp at this
  next => simp at hm

private theorem unique_info (hg : G.WellFormed) (hp : G.PerfectRecall) (i) (v : V) :
    ((G.hist i v).map Prod.fst).Nodup := by
  obtain ⟨r,hr⟩ := hg.acyclic
  induction v using (measure r).wf.induction with
  | h v ih =>
    cases he : G.inEdge v with
    | none => simp [hist,root_path G he]
    | some pl =>
      obtain ⟨u,l⟩ := pl
      have hu := ih u (hr _ _ _ he)
      rw [hist_step G hg i he,List.map_append]
      cases hk : G.kind u <;> cases l <;> simp [lab,hk,hu,List.nodup_append]
      rename_i j I b
      by_cases hij : j = i
      · subst j; simp
        intro a x hm he;subst a
        exact no_self G hg hp i I x ((at_info G hp i I u hk).symm ▸ hm)
      · simp [hij]

private noncomputable def moment (μ : G.Prof → ℝ) (h : G.HTuple) : ℝ :=
  ∑ σ, μ σ * ind (G.ProfConsH σ h)

private theorem small_sys (hg : G.WellFormed) (hp : G.PerfectRecall) (μ : G.Prof → ℝ)
    (hμ : G.IsPlan μ) (H : Finset G.HTuple) :
    ∃ S : Finset G.Prof, S.card ≤ H.card + 1 ∧ ∃ x, G.SysC S H x (moment G μ) := by
  classical
  obtain ⟨S,x,hx,hS,hcard,hmatch⟩ := proposition_6 G hg hp μ hμ H
  refine ⟨S,hcard,x,?_,?_,?_⟩
  · intro σ _
    exact ⟨hx.1 σ, hx.2 ▸ Finset.single_le_sum (fun z _ => hx.1 z) (Finset.mem_univ σ)⟩
  · rw [hS,Finset.sum_filter,← hx.2]
    apply Finset.sum_congr rfl;intro σ _;by_cases he : x σ = 0 <;> simp [he]
  · intro h hm
    rw [moment,hmatch h hm,hS,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro σ _; by_cases he : x σ = 0 <;> simp [he]

private theorem plan_of_sys {S : Finset G.Prof} {H : Finset G.HTuple} {x p}
    (hc : G.SysC S H x p) :
    ∃ μ, G.IsPlan μ ∧ ∀ h ∈ H, p h = moment G μ h := by
  classical
  refine ⟨fun σ => if σ ∈ S then x σ else 0,⟨?_,?_⟩,?_⟩
  · intro σ;dsimp only;split_ifs with hm;exact (hc.1 _ hm).1;exact le_rfl
  · simpa [Finset.sum_ite_mem] using hc.2.1
  · intro h hm
    rw [hc.2.2 h hm,moment]
    simp [ite_mul,Finset.sum_ite_mem]

private theorem sum_moment (μ : G.Prof → ℝ) (c : V → ℝ) (hs : V → G.HTuple) :
    (∑ σ, ∑ v ∈ G.leaves, μ σ * c v * ind (G.ProfConsH σ (hs v))) =
      ∑ v ∈ G.leaves, c v * moment G μ (hs v) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _;rw [moment,Finset.mul_sum]
  apply Finset.sum_congr rfl;intros;ring

private theorem threshold_moment (μ : G.Prof → ℝ) (ω : Fin G.n → ℚ) :
    G.expObj μ ω = ∑ v ∈ G.leaves, (∑ i, (ω i : ℝ) * G.util v i) * G.chanceProb v * moment G μ (G.histTuple v) := by
  unfold expObj
  have hpay (i : Fin G.n) : G.expPay μ i = ∑ v ∈ G.leaves, (G.chanceProb v * G.util v i) * moment G μ (G.histTuple v) := by
    rw [← sum_moment];unfold expPay
    apply Finset.sum_congr rfl;intro σ _;apply Finset.sum_congr rfl;intro v _
    unfold ProfCons;ring
  simp only [hpay,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro v _;simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl;intros;ring

private theorem thr_match {μ : G.Prof → ℝ} {p : G.HTuple → ℝ} (ω : Fin G.n → ℚ) (lam : ℚ)
    (hm : ∀ v ∈ G.leaves, p (G.histTuple v) = moment G μ (G.histTuple v)) :
    G.SysThreshold ω lam p ↔ (lam : ℝ) ≤ G.expObj μ ω := by
  rw [threshold_moment];unfold SysThreshold
  exact iff_of_eq (congrArg _ (Finset.sum_congr rfl (fun v hv => by rw [hm v hv])))


private abbrev Hist := List (ℕ × ℕ)
private theorem cut_unique (s t u v : Hist) (I a b : ℕ)
    (he : s ++ (I,a) :: t = u ++ (I,b) :: v) (hn : ((s ++ (I,a) :: t).map Prod.fst).Nodup) : s = u := by
  classical
  have idx (p q : Hist) (c : ℕ) (hp : ((p ++ (I,c) :: q).map Prod.fst).Nodup) :
      ((p ++ (I,c) :: q).map Prod.fst).idxOf I = p.length := by
    simp only [List.map_append,List.map_cons, List.nodup_append] at hp
    have hh : I ∉ p.map Prod.fst := fun hm => hp.2.2 _ hm _ (List.mem_cons_self ..) rfl
    simp [List.map_append,List.idxOf_append,hh]
  have lhs := idx s t a hn
  have rhs := idx u v b (he ▸ hn)
  rw [he,rhs] at lhs
  have ht := congrArg (List.take s.length) he
  simpa [← lhs] using ht

private theorem info_at_cut (hg : G.WellFormed) (hp : G.PerfectRecall) (i) (v : V)
    (h t : Hist) (J a) (hv : G.hist i v = h ++ (J,a)::t) : G.infoHist i J = h := by
  have hm : (J,a) ∈ G.hist i v := hv ▸ List.mem_append_right _ (List.mem_cons_self ..)
  obtain ⟨r,hr⟩ := hist_entry G hg hp i J a v hm
  have he : G.infoHist i J ++ (J,a)::r = h ++ (J,a)::t := by simpa [List.append_assoc,hv] using hr
  apply cut_unique _ _ _ _ _ _ _ he
  rw [he,← hv];exact unique_info G hg hp i v

private noncomputable def utilityAt (w : V → ℝ) (i : Fin G.n) (h : Hist) : ℝ :=
  ∑ v ∈ G.leaves, ind (G.hist i v = h) * w v

private def consistentTail (i : Fin G.n) (β : G.Strat i) (h : Hist) (v : V) : Prop :=
  h <+: G.hist i v ∧ G.StratCons β ((G.hist i v).drop h.length)

private noncomputable def tailVal (w : V → ℝ) (i : Fin G.n) (β : G.Strat i) (h : Hist) : ℝ :=
  ∑ v ∈ G.leaves, ind (consistentTail G i β h v) * w v

private theorem branch_leaf (hg : G.WellFormed) (hp : G.PerfectRecall) (i)
    (β : G.Strat i) (h : Hist) (v : V) :
    ind (consistentTail G i β h v) =
      ind (G.hist i v = h) + ∑ J : Fin (G.numInfo i), ind (G.infoHist i J.val = h) *
        ind (consistentTail G i β (h ++ [(J.val,(β J).val)]) v) := by
  classical
  by_cases pre : h <+: G.hist i v
  · obtain ⟨t,ht⟩ := pre
    cases t with
    | nil =>
      have hh : G.hist i v = h := by simpa using ht.symm
      have no (J : Fin (G.numInfo i)) : ¬ consistentTail G i β (h ++ [(J.val,(β J).val)]) v := by
        intro hh';have hl := hh'.1.length_le;rw [hh] at hl;simp at hl
      have hx : consistentTail G i β h v := by simp [consistentTail,hh,StratCons]
      simp [ind,no,hx,hh]
    | cons p t =>
      obtain ⟨j,b⟩ := p
      have hv := ht.symm
      have ne : G.hist i v ≠ h := by intro eq;have := congrArg List.length (ht.trans eq);simp at this
      have ht0 : consistentTail G i β h v ↔ G.stratAct β j = some b ∧ G.StratCons β t := by
        simp [consistentTail,hv,StratCons]
      have htn (J : Fin (G.numInfo i)) :
          consistentTail G i β (h ++ [(J.val,(β J).val)]) v ↔
            (J.val = j ∧ (β J).val = b) ∧ G.StratCons β t := by
        unfold consistentTail;rw [hv]
        simp [List.append_assoc]
      by_cases hj : j < G.numInfo i
      · let J : Fin (G.numInfo i) := ⟨j,hj⟩
        have hc := info_at_cut G hg hp i v h t j b hv
        rw [Finset.sum_eq_single J]
        · simp only [ht0,htn,ind,ne,if_false,zero_add]
          change (if G.stratAct β j = some b ∧ G.StratCons β t then _ else _) = _
          simp [J,hc,stratAct,hj]
        · intro K _ hK
          have hkv : K.val ≠ j := fun he => hK (Fin.ext he)
          simp [ind,htn,hkv]
        · simp
      · have hk (J : Fin (G.numInfo i)) : J.val ≠ j := fun e => hj (e ▸ J.isLt)
        simp [ht0,htn,stratAct,hj,ind,ne,hk]
  · have no (J : Fin (G.numInfo i)) : ¬ consistentTail G i β (h ++ [(J.val,(β J).val)]) v :=
      fun h' => pre ((List.prefix_append ..).trans h'.1)
    have ne : G.hist i v ≠ h := fun eq => pre (eq ▸ List.prefix_refl _)
    have hn : ¬ consistentTail G i β h v := fun c => pre c.1
    simp [ind,no,ne,hn]

private theorem tail_rec (hg : G.WellFormed) (hp : G.PerfectRecall) (w : V → ℝ) (i)
    (β : G.Strat i) (h : Hist) :
    tailVal G w i β h = utilityAt G w i h + ∑ J : Fin (G.numInfo i),
      ind (G.infoHist i J.val = h) * tailVal G w i β (h ++ [(J.val,(β J).val)]) := by
  unfold tailVal utilityAt
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (G.numInfo i)))) (t := G.leaves),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro v _
  rw [branch_leaf G hg hp,add_mul,Finset.sum_mul]
  congr 1;apply Finset.sum_congr rfl;intros;ring

private theorem act_pos (hg : G.WellFormed) (i) (J : Fin (G.numInfo i)) : 0 < G.numAct i J.val := by
  obtain ⟨u,hu⟩ := hg.info_nonempty i _ J.isLt
  exact (hg.player_node u i J.val hu).2.1

private noncomputable def pick {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) : Fin n :=
  Classical.choose (Finset.exists_max_image Finset.univ f ⟨⟨0,hn⟩,Finset.mem_univ _⟩)

private theorem pick_ge {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) (a : Fin n) : f a ≤ f (pick hn f) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ f ⟨⟨0,hn⟩,Finset.mem_univ _⟩)).2 a (Finset.mem_univ _)

private noncomputable def cap (i : Fin G.n) := ∑ J : Fin (G.numInfo i), (G.infoHist i J.val).length

private theorem le_cap (i : Fin G.n) (J : Fin (G.numInfo i)) : (G.infoHist i J.val).length ≤ cap G i :=
  Finset.single_le_sum (f := fun J : Fin (G.numInfo i) => (G.infoHist i J.val).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ J)

private noncomputable def boundedValue (hg : G.WellFormed) (w : V → ℝ) (i : Fin G.n) : ℕ → Hist → ℝ
  | 0,h => utilityAt G w i h
  | k+1,h => utilityAt G w i h + ∑ J : Fin (G.numInfo i), ind (G.infoHist i J.val = h) *
      let f := fun a : Fin (G.numAct i J.val) => boundedValue hg w i k (h ++ [(J.val,a.val)])
      f (pick (act_pos G hg i J) f)

private noncomputable def bestH (hg : G.WellFormed) (w : V → ℝ) (i : Fin G.n) (h : Hist) :=
  boundedValue G hg w i (cap G i + 1 - h.length) h

private noncomputable def bestStrat (hg : G.WellFormed) (w : V → ℝ) (i : Fin G.n) : G.Strat i :=
  fun J => pick (act_pos G hg i J) (fun a => bestH G hg w i (G.infoHist i J.val ++ [(J.val,a.val)]))

private noncomputable def bestI (hg : G.WellFormed) (w : V → ℝ) (i : Fin G.n) (J : Fin (G.numInfo i)) :=
  bestH G hg w i (G.infoHist i J.val ++ [(J.val,(bestStrat G hg w i J).val)])

private theorem bestI_ge (hg : G.WellFormed) (w : V → ℝ) (i) (J : Fin (G.numInfo i)) (a : Fin (G.numAct i J.val)) :
    bestH G hg w i (G.infoHist i J.val ++ [(J.val,a.val)]) ≤ bestI G hg w i J :=
  pick_ge (act_pos G hg i J) (fun a => bestH G hg w i (G.infoHist i J.val ++ [(J.val,a.val)])) a

private theorem best_rec (hg : G.WellFormed) (w : V → ℝ) (i) (h : Hist) :
    bestH G hg w i h = utilityAt G w i h + ∑ J : Fin (G.numInfo i),
      ind (G.infoHist i J.val = h) * bestI G hg w i J := by
  classical
  by_cases hl : h.length ≤ cap G i
  · have he : cap G i + 1 - h.length = (cap G i - h.length) + 1 := by omega
    rw [bestH,he,boundedValue]
    congr 1;apply Finset.sum_congr rfl;intro J _
    by_cases hj : G.infoHist i J.val = h
    · have k (a : Fin (G.numAct i J.val)) :
          cap G i + 1 - (G.infoHist i J.val ++ [(J.val,a.val)]).length = cap G i - h.length := by simp [hj]
      simp only [bestI,bestStrat,bestH,hj,List.length_append,List.length_singleton,Nat.add_sub_add_right]
    · simp [ind,hj]
  · have k : cap G i + 1 - h.length = 0 := by omega
    have hj (J : Fin (G.numInfo i)) : G.infoHist i J.val ≠ h := fun he => hl (he ▸ le_cap G i J)
    simp [bestH,k,boundedValue,ind,hj]

private theorem optimal_tail (hg : G.WellFormed) (hp : G.PerfectRecall) (w : V → ℝ) (i)
    (β : G.Strat i) (h : Hist) :
    tailVal G w i β h ≤ bestH G hg w i h ∧ tailVal G w i (bestStrat G hg w i) h = bestH G hg w i h := by
  classical
  rw [tail_rec G hg hp w i β h,tail_rec G hg hp w i (bestStrat G hg w i) h,best_rec G hg w i h]
  refine ⟨add_le_add le_rfl (Finset.sum_le_sum ?_),congrArg (utilityAt G w i h + ·) (Finset.sum_congr rfl ?_)⟩
  · intro J _
    by_cases hj : G.infoHist i J.val = h
    · have hlen := le_cap G i J
      obtain ⟨le,_⟩ := optimal_tail hg hp w i β (h ++ [(J.val,(β J).val)])
      simp [ind,hj];exact le.trans (hj ▸ bestI_ge G hg w i J (β J))
    · simp [ind,hj]
  · intro J _
    by_cases hj : G.infoHist i J.val = h
    · have hlen := le_cap G i J
      obtain ⟨_,eq⟩ := optimal_tail hg hp w i β (h ++ [(J.val,(bestStrat G hg w i J).val)])
      simpa [bestI,hj,ind] using eq
    · simp [ind,hj]
termination_by cap G i + 1 - h.length
decreasing_by all_goals simp only [List.length_append,List.length_singleton];rw [hj] at hlen;omega

private theorem leaf_extends (hg : G.WellFormed) (i : Fin G.n) (v : V) :
    ∃ z ∈ G.leaves, G.hist i v <+: G.hist i z := by
  classical
  obtain ⟨r,hr⟩ := hg.acyclic
  let m := ∑ t, r t
  have hb (t : V) : r t ≤ m := Finset.single_le_sum (fun z _ => Nat.zero_le (r z)) (Finset.mem_univ t)
  induction v using (measure (fun t => m - r t)).wf.induction with
  | h v ih =>
    by_cases hl : G.IsLeaf v
    · exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,List.prefix_refl _⟩
    have child : ∃ z l, G.inEdge z = some (v,l) := by
      cases hv : G.kind v with
      | leaf u => exact (hl ⟨u,hv⟩).elim
      | player j J =>
        have hh := hg.player_node v j J hv
        obtain ⟨z,hz,_⟩ := hh.2.2.2 0 hh.2.1
        exact ⟨z,_,hz⟩
      | chance =>
        by_contra! no
        have hs := hg.chance_sum v hv
        simp [no] at hs
    obtain ⟨z,l,hz⟩ := child
    have hlt := hr z v l hz
    have rel : m - r z < m - r v := by have := hb z;omega
    obtain ⟨w,hw,pre⟩ := ih z rel
    refine ⟨w,hw,List.IsPrefix.trans (l₂ := G.hist i z) ?_ pre⟩
    rw [hist_step G hg i hz];exact List.prefix_append ..

private theorem action_extends (hg : G.WellFormed) (hp : G.PerfectRecall)
    (i) (J : Fin (G.numInfo i)) (a : Fin (G.numAct i J.val)) :
    ∃ v ∈ G.leaves, G.infoHist i J.val ++ [(J.val,a.val)] <+: G.hist i v := by
  obtain ⟨u,hu⟩ := hg.info_nonempty i _ J.isLt
  obtain ⟨z,hz,_⟩ := (hg.player_node u i _ hu).2.2.2 _ a.isLt
  obtain ⟨v,hv,hp'⟩ := leaf_extends G hg i z
  refine ⟨v,hv,?_⟩
  rw [at_info G hp i J.val u hu];simpa [hist_step G hg i hz,lab,show G.kind u = _ from hu] using hp'

private theorem upper_tail (hg : G.WellFormed) (hp : G.PerfectRecall)
    (w : V → ℝ) (i) (d : Hist → ℝ) (b : Fin (G.numInfo i) → ℝ)
    (hr : ∀ h, (∃ v ∈ G.leaves, h <+: G.hist i v) → d h = utilityAt G w i h +
      ∑ J : Fin (G.numInfo i), ind (G.infoHist i J.val = h) * b J)
    (hact : ∀ J (a : Fin (G.numAct i J.val)), d (G.infoHist i J.val ++ [(J.val,a.val)]) ≤ b J)
    (β : G.Strat i) (h : Hist) (hpre : ∃ v ∈ G.leaves, h <+: G.hist i v) :
    tailVal G w i β h ≤ d h := by
  classical
  rw [hr h hpre,tail_rec G hg hp w i β h]
  apply add_le_add le_rfl;apply Finset.sum_le_sum;intro J _
  by_cases he : G.infoHist i J.val = h
  · have pre := action_extends G hg hp i J (β J)
    rw [he] at pre
    have hl := le_cap G i J
    have hh := upper_tail hg hp w i d b hr hact β _ pre
    apply mul_le_mul_of_nonneg_left _ (by simp [ind];split <;> norm_num)
    exact hh.trans (he ▸ hact J (β J))
  · simp [ind,he]
termination_by cap G i + 1 - h.length
decreasing_by simp only [List.length_append,List.length_singleton];rw [he] at hl;omega

private theorem normal_split (σ : G.Prof) (i : Fin G.n) (β : G.Strat i) (v : V) :
    G.ProfCons (G.deviate σ i β) v ↔ G.StratCons β (G.hist i v) ∧ G.ProfConsH σ (G.devNFCCE v i) := by
  constructor
  · intro h
    refine ⟨by simpa [deviate,histTuple] using h i,?_⟩
    intro j;by_cases hj : j = i
    · subst j;simp [devNFCCE,StratCons]
    · simpa [devNFCCE,deviate,Function.update_of_ne hj] using h j
  · rintro ⟨hi,ho⟩ j
    by_cases hj : j = i
    · subst j;simpa [deviate,histTuple] using hi
    · simpa [devNFCCE,deviate,Function.update_of_ne hj] using ho j

private noncomputable def nWeight (p : G.HTuple → ℝ) (i : Fin G.n) (v : V) :=
  G.util v i * G.chanceProb v * p (G.devNFCCE v i)

private noncomputable def nPay (p : G.HTuple → ℝ) (i : Fin G.n) :=
  ∑ v ∈ G.leaves, G.util v i * G.chanceProb v * p (G.histTuple v)

private theorem n_deviation (μ : G.Prof → ℝ) (p : G.HTuple → ℝ)
    (hm : ∀ h ∈ G.relNFCCE, p h = moment G μ h) (i : Fin G.n) (β : G.Strat i) :
    (∑ σ, ∑ v ∈ G.leaves, μ σ * G.chanceProb v * G.util v i *
    ind (G.ProfCons (G.deviate σ i β) v)) = tailVal G (nWeight G p i) i β [] := by
  classical
  unfold tailVal
  have norm : ∀ v, consistentTail G i β [] v ↔ G.StratCons β (G.hist i v) := by intro v;simp [consistentTail]
  simp_rw [propext (norm _)]
  calc
    _ = ∑ σ, ∑ v ∈ G.leaves, μ σ * (ind (G.StratCons β (G.hist i v)) * G.util v i * G.chanceProb v) *
        ind (G.ProfConsH σ (G.devNFCCE v i)) := by
      apply Finset.sum_congr rfl;intro σ _;apply Finset.sum_congr rfl;intro v _
      by_cases hi : G.StratCons β (G.hist i v) <;> by_cases ho : G.ProfConsH σ (G.devNFCCE v i) <;>
        simp [ind,normal_split,hi,ho] <;> ring
    _ = _ := by
      rw [sum_moment];apply Finset.sum_congr rfl;intro v hv
      unfold nWeight
      have hmem : G.devNFCCE v i ∈ G.relNFCCE := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ hv⟩)
      rw [hm _ hmem];ring

private theorem n_honest (μ : G.Prof → ℝ) (p : G.HTuple → ℝ)
    (hm : ∀ h ∈ G.relNFCCE, p h = moment G μ h) (i : Fin G.n) :
    G.expPay μ i = nPay G p i := by
  classical
  unfold expPay nPay
  calc
    _ = ∑ σ, ∑ v ∈ G.leaves, μ σ * (G.util v i * G.chanceProb v) * ind (G.ProfConsH σ (G.histTuple v)) := by
      apply Finset.sum_congr rfl;intro σ _;apply Finset.sum_congr rfl;intro v _;unfold ProfCons;ring
    _ = _ := by
      rw [sum_moment];apply Finset.sum_congr rfl;intro v hv
      rw [hm _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv))]

private noncomputable def nInfo (hg : G.WellFormed) (p : G.HTuple → ℝ) (i : Fin G.n) (j : ℕ) : ℝ :=
  if hj : j < G.numInfo i then bestI G hg (nWeight G p i) i ⟨j,hj⟩ else 0

private theorem util_n (p : G.HTuple → ℝ) (i : Fin G.n) (h : Hist) :
    utilityAt G (nWeight G p i) i h =
      ∑ v ∈ G.leaves, ind (G.hist i v = h) * G.util v i * G.chanceProb v * p (G.devNFCCE v i) := by
  unfold utilityAt nWeight;apply Finset.sum_congr rfl;intros;ring

theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : EFG V) (hG : G.WellFormed)
    (hPR : G.PerfectRecall) (ω : Fin G.n → ℚ) (lam : ℚ) :
    (∃ μ : G.Prof → ℝ, G.IsPlan μ ∧ G.IsNFCCE μ ∧ (lam : ℝ) ≤ G.expObj μ ω) ↔
      ∃ S : Finset G.Prof, S.card ≤ G.relNFCCE.card + 1 ∧ G.SysNFCCE ω lam S := by
  classical
  constructor
  · rintro ⟨μ,hμ,eq,thr⟩
    let p := moment G μ
    obtain ⟨S,hS,x,hc⟩ := small_sys G hG hPR μ hμ G.relNFCCE
    refine ⟨S,hS,x,p,nPay G p,fun i => bestH G hG (nWeight G p i) i,nInfo G hG p,hc,
      fun _ => rfl,?_,?_,?_,(thr_match G ω lam (fun _ _ => rfl)).mpr thr⟩
    · intro i h _;dsimp only;rw [best_rec,util_n];simp [nInfo]
    · intro i J a;simpa only [nInfo,dif_pos J.isLt] using bestI_ge G hG (nWeight G p i) i J a
    · intro i
      let β := bestStrat G hG (nWeight G p i) i
      have h := eq i β
      rw [n_deviation G μ p (fun _ _ => rfl),n_honest G μ p (fun _ _ => rfl)] at h
      exact (optimal_tail G hG hPR (nWeight G p i) i β []).2.ge.trans h
  · rintro ⟨S,_,x,p,e,d,b,hc,he,hr,hact,hle,ht⟩
    obtain ⟨μ,hμ,hm⟩ := plan_of_sys G hc
    refine ⟨μ,hμ,?_,(thr_match G ω lam (fun v hv => hm _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)))).mp ht⟩
    intro i β
    rw [n_deviation G μ p hm,n_honest G μ p hm]
    apply le_trans _ (show d i [] ≤ nPay G p i from (hle i).trans_eq (he i))
    refine upper_tail G hG hPR (nWeight G p i) i (d i) (fun J => b i J.val) ?_ (hact i) β [] ?_
    · intro h hp;rw [util_n];exact hr i h hp
    · obtain ⟨r,_,_⟩ := hG.root_unique
      obtain ⟨z,hz,_⟩ := leaf_extends G hG i r
      exact ⟨z,hz,List.nil_prefix⟩
