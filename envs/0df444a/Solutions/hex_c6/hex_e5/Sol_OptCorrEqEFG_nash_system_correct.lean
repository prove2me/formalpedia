-- Prove2me | solution 1 for OptCorrEqEFG.nash_system_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:48:19.918794+00:00
-- url     : https://prove2.me/submissions/49bad82e-f819-42d4-886c-71433302f91b

import Definitions.hex_52.hex_82.Def_OptCorrEqEFG_NashSystem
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

private noncomputable def mass {i : Fin G.n} (τ : G.BStrat i) (s : G.Strat i) :=
  ∏ I, τ I (s I)
private def agrees {i : Fin G.n} (h : List (ℕ × ℕ)) (I : Fin (G.numInfo i)) (a : Fin (G.numAct i I.val)) : Prop :=
  ∀ b, (I.val,b) ∈ h → a.val = b
private noncomputable def marginal {i : Fin G.n} (τ : G.BStrat i) (h : List (ℕ × ℕ)) :=
  ∏ I, ∑ a, τ I a * ind (agrees G h I a)

private theorem ind_all {α : Type} [Fintype α] (P : α → Prop) :
    ind (∀ j, P j) = ∏ j, ind (P j) := by
  classical
  by_cases h : ∀ j, P j
  · simp [ind,h]
  · obtain ⟨j,hj⟩ := not_forall.mp h
    rw [ind,if_neg h,Finset.prod_eq_zero (Finset.mem_univ j) (by simp [ind,hj])]

private theorem mean (hg : G.WellFormed) (i : Fin G.n) (τ : G.BStrat i) (v : V) :
    (∑ s : G.Strat i, mass G τ s * ind (G.StratCons s (G.hist i v))) = marginal G τ (G.hist i v) := by
  classical
  have valid (I a : ℕ) (hm : (I,a) ∈ G.hist i v) : I < G.numInfo i := by
    obtain ⟨r,hr⟩ := hg.acyclic
    induction v using (measure r).wf.induction with
    | h v ih =>
      cases he : G.inEdge v with
      | none => simp [hist,root_path G he] at hm
      | some e =>
        obtain ⟨u,l⟩ := e
        rw [hist_step G hg i he] at hm
        rcases List.mem_append.mp hm with hm|hm
        · exact ih _ (hr _ _ _ he) hm
        · cases hk : G.kind u <;> cases l <;> simp [lab,hk] at hm
          obtain ⟨rfl,rfl,rfl⟩ := hm
          exact (hg.player_node u _ _ hk).1
  unfold marginal
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl;intro s _
  have he : G.StratCons s (G.hist i v) ↔ ∀ J, agrees G (G.hist i v) J (s J) := by
    constructor
    · intro h J b hb;simpa [stratAct,J.isLt] using h (J.val,b) hb
    · intro h ⟨I,b⟩ hm
      simpa [stratAct,valid I b hm] using h ⟨I,valid I b hm⟩ b hm
  rw [he,ind_all,Finset.prod_mul_distrib];rfl

private theorem empty_marg {i : Fin G.n} (τ : G.BStrat i) (ht : G.IsBStrat τ) :
    marginal G τ [] = 1 := by simp [marginal,agrees,ind,fun J => (ht J).2]

private theorem add_marg {i : Fin G.n} (τ : G.BStrat i) (ht : G.IsBStrat τ)
    (h : List (ℕ × ℕ)) (I : Fin (G.numInfo i)) (a : Fin (G.numAct i I.val))
    (fresh : ∀ b, (I.val,b) ∉ h) :
    marginal G τ (h ++ [(I.val,a.val)]) = marginal G τ h * τ I a := by
  classical
  let m := fun (k : List (ℕ × ℕ)) (J : Fin (G.numInfo i)) =>
    ∑ z, τ J z * ind (agrees G k J z)
  have same (J : Fin (G.numInfo i)) (hj : J ≠ I) : m (h ++ [(I.val,a.val)]) J = m h J := by
    have hn : J.val ≠ I.val := fun e => hj (Fin.ext e)
    simp [m,agrees,hn]
  have old : m h I = 1 := by simp [m,agrees,fresh,ind,(ht I).2]
  have new : m (h ++ [(I.val,a.val)]) I = τ I a := by
    have eqv (z : Fin (G.numAct i I.val)) : agrees G (h ++ [(I.val,a.val)]) I z ↔ a = z := by
      simp [agrees,fresh,Fin.ext_iff,eq_comm]
    simp [m,eqv,ind,mul_ite]
  change (∏ J, m _ J) = (∏ J, m _ J) * _
  rw [← Finset.mul_prod_erase Finset.univ (Finset.mem_univ I) (f := m (h ++ [(I.val,a.val)])),
      ← Finset.mul_prod_erase Finset.univ (Finset.mem_univ I) (f := m h),new,old,one_mul,mul_comm]
  congr 1
  apply Finset.prod_congr rfl;intro J hJ;exact same J (Finset.mem_erase.mp hJ).1

private theorem reach_marg (hg : G.WellFormed) (hp : G.PerfectRecall) (τ : G.BProf)
    (ht : G.IsBehavioral τ) (v : V) :
    G.reach τ v = G.chanceProb v * ∏ i, marginal G (τ i) (G.hist i v) := by
  classical
  obtain ⟨r,hr⟩ := hg.acyclic
  induction v using (measure r).wf.induction with
  | h v ih =>
    cases he : G.inEdge v with
    | none => simp [reach,chanceProb,hist,root_path G he,fun i => empty_marg G (τ i) (ht i)]
    | some e =>
      obtain ⟨u,l⟩ := e
      have old := ih u (hr _ _ _ he)
      have hw : G.reach τ v = G.reach τ u * G.edgeWeight τ (u,l) := by simp [reach,path_succ G hg he]
      rw [hw,old]
      have hc : G.chanceProb v = G.chanceProb u * (match G.kind u,l with
        | .chance,.inl q => (q : ℝ) | _,_ => 1) := by cases hk : G.kind u <;> cases l <;> simp [chanceProb,path_succ G hg he,hk]
      rw [hc]
      cases hk : G.kind u with
      | leaf us => exact (hg.leaf_noChild _ _ _ he ⟨_,hk⟩).elim
      | chance =>
        obtain ⟨q,rfl,_⟩ := hg.chance_label _ _ _ he hk
        simp [edgeWeight,hk,fun j => hist_step G hg j he,lab];ring
      | player i I =>
        obtain ⟨hI,_,hact,_⟩ := hg.player_node u i I hk
        obtain ⟨a,rfl,ha⟩ := hact _ _ he
        let J : Fin (G.numInfo i) := ⟨I,hI⟩
        let b : Fin (G.numAct i J.val) := ⟨a,ha⟩
        have own : marginal G (τ i) (G.hist i v) = marginal G (τ i) (G.hist i u) * τ i J b := by
          rw [hist_step G hg i he];simp only [lab,hk,ite_true,Option.toList_some]
          apply add_marg G _ (ht i) _ J b
          rw [← at_info G hp i I u hk];exact no_self G hg hp i I
        have other (j : Fin G.n) (hj : j ≠ i) : G.hist j v = G.hist j u := by simp [hist_step G hg j he,lab,hk,Ne.symm hj]
        have prod : (∏ j, marginal G (τ j) (G.hist j v)) = (∏ j, marginal G (τ j) (G.hist j u)) * τ i J b := by
          rw [← Finset.mul_prod_erase Finset.univ (Finset.mem_univ i) (f := fun j => marginal G (τ j) (G.hist j v)),
              ← Finset.mul_prod_erase Finset.univ (Finset.mem_univ i) (f := fun j => marginal G (τ j) (G.hist j u)),own]
          have e : (∏ j ∈ Finset.univ.erase i, marginal G (τ j) (G.hist j v)) =
            ∏ j ∈ Finset.univ.erase i, marginal G (τ j) (G.hist j u) := Finset.prod_congr rfl fun j hj => by rw [other j (Finset.mem_erase.mp hj).1]
          rw [e];ring
        rw [prod];simp [hk,edgeWeight,bval,hI,ha,J,b];ring

private theorem behavior_pay (hg : G.WellFormed) (hp : G.PerfectRecall) (τ : G.BProf)
    (ht : G.IsBehavioral τ) (i : Fin G.n) : G.expPay (G.prodPlan τ) i = G.bexpPay τ i := by
  unfold expPay bexpPay
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro v hv
  rw [reach_marg G hg hp τ ht v]
  have hp' : (∑ σ : G.Prof, G.prodPlan τ σ * ind (G.ProfCons σ v)) =
      ∏ j, marginal G (τ j) (G.hist j v) := by
    simp_rw [← mean G hg];rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl;intro σ _
    change (∏ j, mass G (τ j) (σ j)) * ind (∀ j, G.StratCons (σ j) (G.hist j v)) = _
    rw [ind_all,Finset.prod_mul_distrib]
  rw [← hp',Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl;intros;ring

private noncomputable def pureB {i : Fin G.n} (s : G.Strat i) : G.BStrat i :=
  fun I a => if s I = a then 1 else 0
private theorem pure_valid {i : Fin G.n} (s : G.Strat i) : G.IsBStrat (pureB G s) := by
  intro I;constructor
  · intro a;unfold pureB;split <;> norm_num
  · simp [pureB]
private theorem pure_mass {i : Fin G.n} (s z : G.Strat i) : mass G (pureB G s) z = ind (s=z) := by
  unfold mass pureB;rw [show s=z ↔ ∀ J,s J = z J from funext_iff,ind_all];apply Finset.prod_congr rfl;intro J _;by_cases h : s J = z J <;> simp [ind,h]
private noncomputable def restMass (τ : G.BProf) (i : Fin G.n) (σ : G.Prof) :=
  ∏ j ∈ Finset.univ.erase i, mass G (τ j) (σ j)
private theorem mass_split (τ : G.BProf) (i : Fin G.n) (σ : G.Prof) :
    G.prodPlan τ σ = mass G (τ i) (σ i) * restMass G τ i σ :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

private noncomputable def purePay (τ : G.BProf) (i : Fin G.n) (s : G.Strat i) :=
  G.expPay (G.prodPlan (G.bdeviate τ i (pureB G s))) i
private noncomputable def pureU (i : Fin G.n) (σ : G.Prof) :=
  ∑ v ∈ G.leaves, G.chanceProb v * G.util v i * ind (G.ProfCons σ v)
private theorem exp_sum (μ : G.Prof → ℝ) (i : Fin G.n) :
    G.expPay μ i = ∑ σ, μ σ * pureU G i σ := by
  unfold expPay pureU;simp_rw [Finset.mul_sum];apply Finset.sum_congr rfl
  intro σ _;apply Finset.sum_congr rfl;intros;ring
private theorem pure_eq (τ : G.BProf) (i : Fin G.n) (s : G.Strat i) :
    purePay G τ i s = ∑ w : (j : {j : Fin G.n // j ≠ i}) → G.Strat j.val,
      let σ := (Equiv.piSplitAt i G.Strat).symm (s,w)
      restMass G τ i σ * pureU G i σ := by
  classical
  let e := Equiv.piSplitAt i G.Strat
  unfold purePay;rw [exp_sum,← e.symm.sum_comp,Fintype.sum_prod_type]
  have formula (z : G.Strat i) (w) :
      G.prodPlan (G.bdeviate τ i (pureB G s)) (e.symm (z,w)) =
      ind (s=z) * restMass G τ i (e.symm (z,w)) := by
    rw [mass_split G _ i]
    have at_i : e.symm (z,w) i = z := by simp [e,Equiv.piSplitAt]
    simp only [at_i,bdeviate,Function.update_self,pure_mass]
    congr 1
    apply Finset.prod_congr rfl;intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  simp_rw [formula]
  simp [ind,ite_mul,e]

private theorem average_pay (τ : G.BProf) (i : Fin G.n) :
    G.expPay (G.prodPlan τ) i = ∑ s, mass G (τ i) s * purePay G τ i s := by
  classical
  let e := Equiv.piSplitAt i G.Strat
  rw [exp_sum,← e.symm.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro s _
  rw [pure_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro w _
  rw [mass_split G _ i]
  have at_i : e.symm (s,w) i = s := by simp [e,Equiv.piSplitAt]
  rw [at_i,mul_assoc]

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

private def own (i : Fin G.n) (e : V × (ℚ ⊕ ℕ)) : Option (ℕ × ℕ) :=
  match G.kind e.1, e.2 with
  | NodeKind.player j I, Sum.inr a => if j = i then some (I,a) else none
  | _, _ => none

private theorem factor (τ : G.BProf) (i : Fin G.n) (α : G.BStrat i)
    (p : List (V × (ℚ ⊕ ℕ))) :
    (p.map (G.edgeWeight (G.bdeviate τ i α))).prod =
      ((p.filterMap (own G i)).map (fun z => G.bval (G.bdeviate τ i α) i z.1 z.2)).prod *
      (p.map (fun e => if (own G i e).isSome then 1 else G.edgeWeight τ e)).prod := by
  induction p with
  | nil => simp
  | cons e p ih =>
    let f := fun z : ℕ × ℕ => G.bval (G.bdeviate τ i α) i z.1 z.2
    have step : G.edgeWeight (G.bdeviate τ i α) e =
        ((own G i e).map f).getD 1 *
        (if (own G i e).isSome then 1 else G.edgeWeight τ e) := by
      rcases e with ⟨u, l⟩
      cases hk : G.kind u with
      | player j I =>
        cases l with
        | inl q => simp [own, edgeWeight, hk]
        | inr a =>
          by_cases hj : j = i
          · subst j; simp [f, own, hk, edgeWeight]
          · simp [own, hk, hj, edgeWeight, bval, bdeviate]
      | chance => cases l <;> simp [own, hk, edgeWeight]
      | leaf u' => cases l <;> simp [own, hk, edgeWeight]
    simp only [List.map_cons, List.prod_cons, ih, step, List.filterMap_cons]
    cases ho : own G i e with
    | none => simp <;> ring
    | some z => simp [f] <;> ring


private theorem pure_path (τ : G.BProf) (i : Fin G.n) (s : G.Strat i) (v : V) :
    G.reach (G.bdeviate τ i (pureB G s)) v =
      ind (G.StratCons s (G.hist i v)) * G.opponentsReach τ i v := by
  classical
  rw [reach,factor]
  have hh : (G.path v).filterMap (own G i) = G.hist i v := rfl
  rw [hh]
  congr 1
  · have base (I a : ℕ) : G.bval (G.bdeviate τ i (pureB G s)) i I a =
        ind (G.stratAct s I = some a) := by
      by_cases hI : I < G.numInfo i
      · by_cases ha : a < G.numAct i I
        · simp [bdeviate,bval,hI,ha,pureB,stratAct,ind,Fin.ext_iff]
        · have hn : (s ⟨I,hI⟩).val ≠ a := fun he => ha (he ▸ (s ⟨I,hI⟩).isLt)
          simp [bval,hI,ha,ind,stratAct,hn]
      · simp [bval,hI,ind,stratAct]
    generalize G.hist i v = l
    induction l with
    | nil => simp [ind,StratCons]
    | cons p l ih =>
      simp only [List.map_cons,List.prod_cons];rw [ih,base]
      have he : G.StratCons s (p::l) ↔ G.stratAct s p.1 = some p.2 ∧ G.StratCons s l := by
        simp [StratCons]
      rw [he];by_cases h1 : G.stratAct s p.1 = some p.2 <;> by_cases h2 : G.StratCons s l <;> simp [h1,h2,ind]
  · unfold opponentsReach;congr 1;apply List.map_congr_left
    rintro ⟨u,l⟩ _;cases hk : G.kind u <;> cases l <;> simp [own,hk]

private theorem pure_tail (hg : G.WellFormed) (hp : G.PerfectRecall) (τ : G.BProf) (ht : G.IsBehavioral τ)
    (i : Fin G.n) (s : G.Strat i) :
    purePay G τ i s = tailVal G (fun v => G.util v i * G.opponentsReach τ i v) i s [] := by
  have hv : G.IsBehavioral (G.bdeviate τ i (pureB G s)) := by
    intro j;by_cases hj : j=i
    · subst j;simpa [bdeviate] using pure_valid G s
    · simpa [bdeviate,hj] using ht j
  unfold purePay;rw [behavior_pay G hg hp _ hv]
  unfold bexpPay tailVal
  apply Finset.sum_congr rfl;intro v _
  simp [pure_path,consistentTail];ring

private theorem pure_bound_iff (hg : G.WellFormed) (hp : G.PerfectRecall) (τ : G.BProf) (ht : G.IsBehavioral τ) :
    G.IsNash τ ↔ ∀ i s, purePay G τ i s ≤ G.bexpPay τ i := by
  constructor
  · intro hn i s
    have hv : G.IsBehavioral (G.bdeviate τ i (pureB G s)) := by
      intro j;by_cases hj : j=i
      · subst j;simpa [bdeviate] using pure_valid G s
      · simpa [bdeviate,hj] using ht j
    unfold purePay;rw [behavior_pay G hg hp _ hv];exact hn i _ (pure_valid G s)
  · intro hb i α hα
    let σ := G.bdeviate τ i α
    have hv : G.IsBehavioral σ := by
      intro j;by_cases hj : j=i
      · subst j;simpa [σ,bdeviate] using hα
      · simpa [σ,bdeviate,hj] using ht j
    change G.bexpPay σ i ≤ _
    rw [← behavior_pay G hg hp _ hv i,average_pay]
    have norm : ∑ s, mass G (σ i) s = 1 := by
      unfold mass;rw [← Fintype.prod_sum];simp [fun J => (hv i J).2]
    calc
      _ ≤ ∑ s, mass G (σ i) s * G.bexpPay τ i := by
        apply Finset.sum_le_sum;intro s _
        have he : purePay G σ i s = purePay G τ i s := by simp [purePay,σ,bdeviate,Function.update_idem]
        rw [he];exact mul_le_mul_of_nonneg_left (hb i s) (Finset.prod_nonneg fun J _ => (hv i J).1 _)
      _ = _ := by rw [← Finset.sum_mul,norm,one_mul]

theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : EFG V) (hg : G.WellFormed)
    (hp : G.PerfectRecall) (ω : Fin G.n → ℚ) (lam : ℚ) :
    (∃ τ : G.BProf, G.IsBehavioral τ ∧ G.IsNash τ ∧ (lam : ℝ) ≤ G.bexpObj τ ω) ↔
      G.NashSystem ω lam := by
  classical
  constructor
  · rintro ⟨τ,ht,hn,hl⟩
    let w := fun i v => G.util v i * G.opponentsReach τ i v
    refine ⟨τ,G.bexpPay τ,fun i => bestH G hg (w i) i,fun i => bestI G hg (w i) i,ht,fun _ => rfl,?_,?_,?_,hl⟩
    · intro i h _;exact best_rec G hg (w i) i h
    · intro i I a;exact bestI_ge G hg (w i) i I a
    · intro i
      let s := bestStrat G hg (w i) i
      have h := (pure_bound_iff G hg hp τ ht).mp hn i s
      rw [pure_tail G hg hp τ ht i s] at h
      exact (optimal_tail G hg hp (w i) i s []).2.ge.trans h
  · rintro ⟨τ,u,d,b,ht,hu,hd,hb,hi,hl⟩
    refine ⟨τ,ht,(pure_bound_iff G hg hp τ ht).mpr ?_,by simpa [bexpObj,hu] using hl⟩
    intro i s;rw [pure_tail G hg hp τ ht i s]
    apply le_trans _ ((hi i).trans_eq (hu i))
    apply upper_tail G hg hp _ i (d i) (b i) (hd i) (hb i) s []
    obtain ⟨r,_,_⟩ := hg.root_unique
    obtain ⟨z,hz,_⟩ := leaf_extends G hg i r
    exact ⟨z,hz,List.nil_prefix⟩
