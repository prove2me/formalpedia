-- Prove2me | solution 1 for OptCorrEqEFG.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:18:25.103715+00:00
-- url     : https://prove2.me/submissions/1f39ddc7-afd4-4d9b-bb84-02858d71c4ec

import Definitions.hex_89.hex_18.Def_OptCorrEqEFG_Behavioral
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

private theorem prior_rank (r : V → ℕ)
    (hr : ∀ v u l, G.inEdge v = some (u,l) → r u < r v)
    (v : V) : ∀ u l, (u,l) ∈ G.path v → r u < r v := by
  have aux (k) (w : V) : ∀ u l, (u,l) ∈ G.pathAux k w → r u < r w := by
    induction k generalizing w with
    | zero => simp [pathAux]
    | succ k ih =>
      cases he : G.inEdge w with
      | none => simp [pathAux,he]
      | some pl =>
        obtain ⟨p,b⟩ := pl
        intro u l hm
        simp only [pathAux,he,List.mem_append,List.mem_singleton] at hm
        rcases hm with hm | hm
        · exact (ih p u l hm).trans (hr _ _ _ he)
        · cases hm; exact hr _ _ _ he
  exact aux _ v

private theorem from_rec (hg : G.WellFormed) (τ : G.BProf) {w u : V} {l}
    (he : G.inEdge w = some (u,l)) (v : V) (hne : v ≠ w) :
    G.reachFrom τ v w = G.reachFrom τ v u * G.edgeWeight τ (u,l) := by
  classical
  have hp := path_succ G hg he
  have iff' : G.Reaches v w ↔ G.Reaches v u := by
    simp [Reaches,hp,hne,or_comm,or_left_comm,exists_or]
  by_cases hv : G.Reaches v u
  · have pref (z : V) (hz : G.Reaches v z) : (G.path v).length ≤ (G.path z).length := by
      obtain ⟨r,hr⟩ := hg.acyclic
      induction z using (measure r).wf.induction with
      | h z ih =>
        rcases hz with rfl | ⟨c,hc⟩
        · rfl
        cases hpar : G.inEdge z with
        | none => simp [root_path G hpar] at hc
        | some pl =>
          obtain ⟨y,b⟩ := pl
          rw [path_succ G hg hpar] at hc ⊢
          apply Nat.le_trans (m := (G.path y).length)
          · apply ih y (hr _ _ _ hpar)
            rcases List.mem_append.mp hc with hm | hm
            · exact Or.inr ⟨c,hm⟩
            · simp only [List.mem_singleton,Prod.mk.injEq] at hm
              exact Or.inl hm.1
          · simp
    simp [reachFrom,hv,iff'.2 hv,hp,List.drop_append,pref u hv,
      Nat.sub_eq_zero_of_le (pref u hv)]
  · simp [reachFrom,hv,iff',hv]

private theorem reach_split (hg : G.WellFormed) (τ : G.BProf) (i) (I : Fin (G.numInfo i))
    (v : V) (hv : G.InInfo i I.val v) (w : V) (hne : v ≠ w) :
    G.reachFrom τ v w = ∑ a : Fin (G.numAct i I.val), τ i I a *
      (match G.actChild v a.val with | some z => G.reachFrom τ z w | none => 0) := by
  classical
  have children := (hg.player_node v i I.val hv).2.2.2
  choose c hc using fun a : Fin (G.numAct i I.val) => (children a.val a.isLt).exists
  have child (a) : G.actChild v a.val = some (c a) := by
    unfold actChild
    split
    next h => congr 1; exact (children a.val a.isLt).unique (Classical.choose_spec h) (hc a)
    next h => exact (h ⟨_,hc a⟩).elim
  simp_rw [child]
  obtain ⟨r,hr⟩ := hg.acyclic
  induction w using (measure r).wf.induction with
  | h w ih =>
    cases hp : G.inEdge w with
    | none =>
      have hn (a) : c a ≠ w := by rintro e; simpa [e,hp] using hc a
      simp [reachFrom,Reaches,root_path G hp,hne,hn]
    | some pl =>
      obtain ⟨u,b⟩ := pl
      rw [from_rec G hg τ hp v hne]
      by_cases hu : v = u
      · subst u
        obtain ⟨x, rfl,hx⟩ := (hg.player_node v i I.val hv).2.2.1 w _ hp
        let a : Fin (G.numAct i I.val) := ⟨x,hx⟩
        have eqc : c a = w := (children x hx).unique (hc a) hp
        have ww (z : V) : G.reachFrom τ z z = 1 := by simp [reachFrom,Reaches]
        rw [Finset.sum_eq_single a,eqc,ww,ww,one_mul,mul_one]
        · simp [edgeWeight,show G.kind v = _ from hv,bval,I.isLt,hx,a]
        · intro j _ hj
          have hn : c j ≠ w := by
            intro e
            have he := hc j
            rw [e,hp] at he
            exact hj (Fin.ext (by simpa using he.symm))
          have hrj : ¬ G.Reaches (c j) v := by
            have hlt := hr _ _ _ (hc j)
            rintro (he | ⟨l,hl⟩)
            · rw [he] at hlt; exact hlt.false
            · have := prior_rank G r hr v _ l hl; omega
          rw [from_rec G hg τ hp _ hn]
          simp [reachFrom,hrj]
        · simp
      · have hn (a) : c a ≠ w := by
          intro e
          have he := hc a
          rw [e,hp] at he
          exact hu (by simpa using (congrArg (Option.map Prod.fst) he).symm)
        simp_rw [from_rec G hg τ hp _ (hn _)]
        rw [ih u (hr _ _ _ hp) hu,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        ring

theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : EFG V) (hg : G.WellFormed)
    (_ : G.PerfectRecall) (τ : G.BProf) (hτ : G.IsBehavioral τ) (i : Fin G.n)
    (I : Fin (G.numInfo i)) : ∑ a, τ i I a * G.delta τ i I a = 0 := by
  classical
  by_cases hr : G.ReachableUnder τ i I.val
  · simp only [delta,hr,if_true,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
      (hτ i I).2,one_mul,sub_eq_zero]
    unfold expFromAct expFromInfo
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w hw
    simp_rw [← mul_assoc, ← Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v hv
    have hI := (Finset.mem_filter.mp hv).2
    have hne : v ≠ w := by
      rintro rfl
      obtain ⟨u,hu⟩ := (Finset.mem_filter.mp hw).2
      cases (show G.kind v = _ from hI).symm.trans hu
    rw [reach_split G hg τ i I v hI w hne,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    cases G.actChild v a.val <;> simp_all only <;> ring
  · simp [delta,hr]
