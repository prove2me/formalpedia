-- Prove2me | solution 1 for AgnosticTNS.Aux.TCS.tree_cut_schedule_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:07:25.313259+00:00
-- url     : https://prove2.me/submissions/292e8737-dfc9-4df6-9dc2-fd6853cac9e4

import Mathlib
import Theorems.hex_ad.hex_e0.Thm_AgnosticTNS_Aux_R614_lemma_6_13
import Definitions.hex_25.hex_e1.Def_AgnosticTNS_Supplement_aR
import Definitions.hex_1a.hex_2d.Def_AgnosticTNS_rr
open Classical
namespace AgnosticTNS.Aux.TCSpf
open AgnosticTNS

variable {n : ℕ} {T : SimpleGraph (Fin n)}

lemma tri (hT : T.IsTree) (a b c : Fin n) : T.dist a c ≤ T.dist a b + T.dist b c :=
  hT.connected.dist_triangle

lemma dist_zero_iff (hT : T.IsTree) {a b : Fin n} : T.dist a b = 0 ↔ a = b := by
  constructor
  · intro h
    rcases (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable).1 h with h | h
    · exact h
    · exact absurd (hT.connected.preconnected a b) h
  · rintro rfl; exact SimpleGraph.dist_self

lemma dist_adj {a b : Fin n} (h : T.Adj a b) : T.dist a b = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr h

lemma exists_pen (hT : T.IsTree) {a u : Fin n} {m : ℕ} (h : T.dist a u = m + 1) :
    ∃ w, T.Adj w u ∧ T.dist a w = m := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist a u
  cases hr : p.reverse with
  | nil => simp at h
  | cons hadj rest =>
    rename_i w
    have hlen : rest.length + 1 = m + 1 := by
      have := congrArg SimpleGraph.Walk.length hr
      simp [SimpleGraph.Walk.length_reverse] at this; omega
    have h1 : T.dist a w ≤ m := by
      rw [SimpleGraph.dist_comm]; have := SimpleGraph.dist_le rest; omega
    have h2 := tri hT a w u
    rw [SimpleGraph.dist_comm (u := w), dist_adj hadj] at h2
    exact ⟨w, hadj.symm, by omega⟩

lemma exists_fst (hT : T.IsTree) {a u : Fin n} {m : ℕ} (h : T.dist a u = m + 1) :
    ∃ c, T.Adj a c ∧ T.dist c u = m := by
  rw [SimpleGraph.dist_comm] at h
  obtain ⟨c, hc, hd⟩ := exists_pen hT h
  exact ⟨c, hc.symm, by rw [SimpleGraph.dist_comm]; exact hd⟩

lemma dist_ne_of_adj (hT : T.IsTree) (ℓ : Fin n) {u w : Fin n} (h : T.Adj u w) :
    T.dist ℓ u ≠ T.dist ℓ w := by
  intro heq
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist ℓ u
  have pp := p.isPath_of_length_eq_dist hp
  by_cases hw : w ∈ p.support
  · have hlt := p.length_takeUntil_lt_length hw h.ne.symm
    have := SimpleGraph.dist_le (p.takeUntil w hw)
    omega
  · have hq := pp.concat hw h
    obtain ⟨p2, hp2⟩ := hT.connected.exists_walk_length_eq_dist ℓ w
    have pp2 := p2.isPath_of_length_eq_dist hp2
    have := (hT.isAcyclic.subsingleton_path ℓ w).elim ⟨_, hq⟩ ⟨_, pp2⟩
    have hl := congrArg (fun q : T.Path ℓ w => q.1.length) this
    simp only [SimpleGraph.Walk.length_concat] at hl
    omega

lemma parent_unique' (hT : T.IsTree) (ℓ : Fin n) {u w1 w2 : Fin n} (h1 : T.Adj w1 u)
    (h2 : T.Adj w2 u) (e1 : T.dist ℓ w1 + 1 = T.dist ℓ u) (e2 : T.dist ℓ w2 + 1 = T.dist ℓ u) :
    w1 = w2 := by
  obtain ⟨p1, hp1⟩ := hT.connected.exists_walk_length_eq_dist ℓ w1
  obtain ⟨p2, hp2⟩ := hT.connected.exists_walk_length_eq_dist ℓ w2
  have nu1 : u ∉ p1.support := by
    intro hu
    have := SimpleGraph.dist_le (p1.takeUntil u hu)
    have := p1.length_takeUntil_le_length hu
    omega
  have nu2 : u ∉ p2.support := by
    intro hu
    have := SimpleGraph.dist_le (p2.takeUntil u hu)
    have := p2.length_takeUntil_le_length hu
    omega
  have q1 := (p1.isPath_of_length_eq_dist hp1).concat nu1 h1
  have q2 := (p2.isPath_of_length_eq_dist hp2).concat nu2 h2
  have := (hT.isAcyclic.subsingleton_path ℓ u).elim ⟨_, q1⟩ ⟨_, q2⟩
  have he : p1.concat h1 = p2.concat h2 := congrArg Subtype.val this
  obtain ⟨hv, _⟩ := SimpleGraph.Walk.concat_inj he
  exact hv

/-- ancestor uniqueness -/
lemma anc_unique (hT : T.IsTree) (ℓ : Fin n) : ∀ (m : ℕ) (u a b : Fin n),
    T.dist a u = m → T.dist b u = m → T.dist ℓ a = T.dist ℓ b →
    T.dist ℓ u = T.dist ℓ a + m → a = b := by
  intro m
  induction m with
  | zero =>
    intro u a b ha hb _ _
    rw [dist_zero_iff hT] at ha hb; rw [ha, hb]
  | succ m ih =>
    intro u a b ha hb hab hu
    obtain ⟨wa, hwa, hda⟩ := exists_pen hT ha
    obtain ⟨wb, hwb, hdb⟩ := exists_pen hT hb
    have t1 := tri hT ℓ a wa
    have t2 := tri hT ℓ wa u
    rw [dist_adj hwa] at t2
    have t3 := tri hT ℓ b wb
    have t4 := tri hT ℓ wb u
    rw [dist_adj hwb] at t4
    have ea : T.dist ℓ wa + 1 = T.dist ℓ u := by omega
    have eb : T.dist ℓ wb + 1 = T.dist ℓ u := by omega
    have hw := parent_unique' hT ℓ hwa hwb ea eb
    subst hw
    exact ih wa a b hda hdb hab (by omega)

/-- an edge leaving the subtree of `v` is the edge from `v` to its parent -/
lemma cut_edge (hT : T.IsTree) (ℓ v : Fin n) {u w : Fin n}
    (hu : T.dist ℓ u = T.dist ℓ v + T.dist v u) (hw : ¬ T.dist ℓ w = T.dist ℓ v + T.dist v w)
    (h : T.Adj u w) : u = v ∧ T.Adj w v ∧ T.dist ℓ w + 1 = T.dist ℓ v := by
  have hne := dist_ne_of_adj hT ℓ h
  rcases SimpleGraph.Adj.diff_dist_adj (u := ℓ) h with e | e | e
  · exact absurd e.symm hne
  · exfalso; apply hw
    have := tri hT ℓ v w
    have := tri hT v u w
    rw [dist_adj h] at this
    omega
  · have e' : T.dist ℓ w + 1 = T.dist ℓ u := by
      rcases Nat.eq_zero_or_pos (T.dist ℓ u) with h0 | h0
      · exact absurd (by omega) hne
      · omega
    by_cases huv : u = v
    · subst huv; exact ⟨rfl, h.symm, e'⟩
    · exfalso
      obtain ⟨m, hm⟩ : ∃ m, T.dist v u = m + 1 := by
        rcases Nat.exists_eq_succ_of_ne_zero (fun h0 => huv ((dist_zero_iff hT).1 h0).symm) with
          ⟨m, hm⟩
        exact ⟨m, hm⟩
      obtain ⟨w', hw', hdw'⟩ := exists_pen hT hm
      have t1 := tri hT ℓ v w'
      have t2 := tri hT ℓ w' u
      rw [dist_adj hw'] at t2
      have e2 : T.dist ℓ w' + 1 = T.dist ℓ u := by omega
      have := parent_unique' hT ℓ hw' h.symm e2 e'
      subst this
      apply hw; omega


lemma subtree_decomp (hT : T.IsTree) (ℓ v u : Fin n) :
    T.dist ℓ u = T.dist ℓ v + T.dist v u ↔ u = v ∨ ∃ c, (T.Adj v c ∧ T.dist ℓ c = T.dist ℓ v + 1) ∧
      T.dist ℓ u = T.dist ℓ c + T.dist c u := by
  constructor
  · intro hu
    by_cases huv : u = v
    · exact Or.inl huv
    · right
      have hne : T.dist v u ≠ 0 := fun h0 => huv ((dist_zero_iff hT).1 h0).symm
      obtain ⟨m, hm⟩ : ∃ m, T.dist v u = m + 1 := ⟨T.dist v u - 1, by omega⟩
      obtain ⟨c, hc, hdc⟩ := exists_fst hT hm
      have t1 := tri hT ℓ v c
      rw [dist_adj hc] at t1
      have t2 := tri hT ℓ c u
      exact ⟨c, ⟨hc, by omega⟩, by omega⟩
  · rintro (rfl | ⟨c, ⟨hc1, hc2⟩, hc3⟩)
    · simp [SimpleGraph.dist_self]
    · have t1 := tri hT ℓ v u
      have t2 := tri hT v c u
      rw [dist_adj hc1] at t2
      omega

noncomputable def ord (T : SimpleGraph (Fin n)) (ℓ : Fin n) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun v => OrderDual.toDual (T.dist ℓ v))

lemma ord_anti (ℓ : Fin n) {k j : Fin n} (h : k ≤ j) :
    T.dist ℓ (ord T ℓ j) ≤ T.dist ℓ (ord T ℓ k) := by
  have := Tuple.monotone_sort (fun v => OrderDual.toDual (T.dist ℓ v)) h
  simpa [ord] using this

lemma ord_last (hT : T.IsTree) (ℓ : Fin n) (h : 0 < n) : ord T ℓ ⟨n - 1, by omega⟩ = ℓ := by
  have hle : (ord T ℓ).symm ℓ ≤ ⟨n - 1, by omega⟩ := by
    rw [Fin.le_iff_val_le_val]; have := ((ord T ℓ).symm ℓ).isLt; simp only; omega
  have := ord_anti (T := T) ℓ hle
  rw [Equiv.apply_symm_apply, SimpleGraph.dist_self] at this
  exact ((dist_zero_iff hT).1 (by omega)).symm

noncomputable def rsSeq (hT : T.IsTree) (ℓ : Fin n) (hn : 1 ≤ n) : LearningSequence n where
  L := n
  L_pos := by omega
  S k := Finset.univ.filter fun u => T.dist ℓ u = T.dist ℓ (ord T ℓ k) + T.dist (ord T ℓ k) u
  I k := Finset.univ.filter fun j => T.Adj (ord T ℓ k) (ord T ℓ j) ∧
      T.dist ℓ (ord T ℓ j) = T.dist ℓ (ord T ℓ k) + 1
  F k := {ord T ℓ k}
  S_nonempty k := ⟨ord T ℓ k, by simp [SimpleGraph.dist_self]⟩
  I_lt k j hj := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hc
    push Not at hc
    have := ord_anti (T := T) ℓ hc
    omega
  S_eq k := by
    ext u
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rw [subtree_decomp hT ℓ (ord T ℓ k) u]
    constructor
    · rintro (h | ⟨c, hc1, hc2⟩)
      · exact Or.inl h
      · refine Or.inr ⟨(ord T ℓ).symm c, ?_⟩
        rw [Equiv.apply_symm_apply]; exact ⟨hc1, hc2⟩
    · rintro (h | ⟨j, hj1, hj2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_, hj1, hj2⟩
  F_disjoint_S k j hj := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  S_disjoint k j hj j' hj' hne := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
    rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hu'
    exact hne ((ord T ℓ).injective (anc_unique hT ℓ _ u _ _ rfl (by omega) (by omega) hu))
  F_disjoint i j hij := by
    rw [Finset.disjoint_singleton]
    exact fun h => hij ((ord T ℓ).injective h)
  parent_unique j hj := by
    have hσj : ord T ℓ j ≠ ℓ := by
      intro h
      apply hj
      have := (ord T ℓ).injective (h.trans (ord_last hT ℓ (by omega)).symm)
      rw [this]
    have hne : T.dist ℓ (ord T ℓ j) ≠ 0 := fun h0 => hσj ((dist_zero_iff hT).1 h0).symm
    obtain ⟨m, hm⟩ : ∃ m, T.dist ℓ (ord T ℓ j) = m + 1 := ⟨_ - 1, (Nat.succ_pred_eq_of_ne_zero hne).symm⟩
    obtain ⟨p, hp, hdp⟩ := exists_pen hT hm
    refine ⟨(ord T ℓ).symm p, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
      exact ⟨hp, by omega⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have := parent_unique' hT ℓ hi.1 hp (by omega) (by omega)
      rw [Equiv.eq_symm_apply]; exact this
  root_no_parent i := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro _
    rw [ord_last hT ℓ (by omega), SimpleGraph.dist_self]
    omega
  S_root := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [ord_last hT ℓ (by omega), SimpleGraph.dist_self, zero_add]


/-- the rooted subtree of `v` equals the `v`-side of the edge to its parent `p` -/
lemma subtree_eq_side (hT : T.IsTree) (ℓ v p : Fin n) (hp : T.Adj p v)
    (hpd : T.dist ℓ p + 1 = T.dist ℓ v) (u : Fin n) :
    T.dist ℓ u = T.dist ℓ v + T.dist v u ↔ T.dist p u = T.dist v u + 1 := by
  have hpv : T.dist p v = 1 := dist_adj hp
  have hvp : T.dist v p = 1 := dist_adj hp.symm
  constructor
  · intro hu
    have t1 := tri hT p v u
    have t2 := tri hT ℓ p u
    omega
  · suffices H : ∀ m u, T.dist v u = m → T.dist p u = m + 1 →
        T.dist ℓ u = T.dist ℓ v + T.dist v u from fun h => H _ u rfl h
    intro m
    induction m with
    | zero =>
      intro u hu _
      rw [dist_zero_iff hT] at hu; subst hu; simp [SimpleGraph.dist_self]
    | succ m ih =>
      intro u hu hpu
      obtain ⟨w, hwu, hdw⟩ := exists_pen hT hu
      have t1 := tri hT p w u
      rw [dist_adj hwu] at t1
      have t2 := tri hT p v w
      have hw := ih w hdw (by omega)
      by_contra hc
      obtain ⟨rfl, hadj, hd⟩ := cut_edge hT ℓ v hw hc hwu
      have := parent_unique' hT ℓ hadj hp hd hpd
      subst this
      rw [SimpleGraph.dist_self] at hpu; omega

variable {m : ℕ}

lemma disj_biUnion (X : Fin m → Finset (Fin n)) (hdisj : ∀ s t, s ≠ t → Disjoint (X s) (X t))
    {A B : Finset (Fin m)} (h : Disjoint A B) : Disjoint (A.biUnion X) (B.biUnion X) := by
  rw [Finset.disjoint_biUnion_left]
  intro a ha
  rw [Finset.disjoint_biUnion_right]
  intro b hb
  exact hdisj a b (fun hab => Finset.disjoint_left.1 h ha (hab ▸ hb))

/-- push a learning sequence on the bag indices forward along a partition into nonempty bags -/
def push (Ls : LearningSequence m) (X : Fin m → Finset (Fin n)) (hne : ∀ t, (X t).Nonempty)
    (hdisj : ∀ s t, s ≠ t → Disjoint (X s) (X t)) (hcov : ∀ v, ∃ t, v ∈ X t) :
    LearningSequence n where
  L := Ls.L
  L_pos := Ls.L_pos
  S i := (Ls.S i).biUnion X
  I := Ls.I
  F i := (Ls.F i).biUnion X
  S_nonempty i := by
    obtain ⟨t, ht⟩ := Ls.S_nonempty i
    obtain ⟨v, hv⟩ := hne t
    exact ⟨v, Finset.mem_biUnion.2 ⟨t, ht, hv⟩⟩
  I_lt := Ls.I_lt
  S_eq i := by
    rw [Ls.S_eq i, Finset.union_biUnion, Finset.biUnion_biUnion]
  F_disjoint_S i j hj := disj_biUnion X hdisj (Ls.F_disjoint_S i j hj)
  S_disjoint i j hj k hk hjk := disj_biUnion X hdisj (Ls.S_disjoint i j hj k hk hjk)
  F_disjoint i j hij := disj_biUnion X hdisj (Ls.F_disjoint i j hij)
  parent_unique := Ls.parent_unique
  root_no_parent := Ls.root_no_parent
  S_root := by
    show (Ls.S ⟨Ls.L - 1, _⟩).biUnion X = Finset.univ
    rw [Ls.S_root]
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact hcov v

lemma clog_pow_le (d χ k : ℕ) (hd : 2 ≤ d) : Nat.clog d (χ ^ k) ≤ k * Nat.clog d χ := by
  apply Nat.clog_le_of_le_pow
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by omega) χ) k

lemma cut_univ' (G : SimpleGraph (Fin n)) : cut G Finset.univ = ∅ := by
  unfold cut; ext e; simp

end AgnosticTNS.Aux.TCSpf

open AgnosticTNS AgnosticTNS.Supplement AgnosticTNS.Aux.TCSpf in
theorem solution (n d χ k : ℕ) (G : SimpleGraph (Fin n)) (D : TreeCutDecomp n) (hn : 1 ≤ n)
    (hd : 2 ≤ d) (hχ : 1 ≤ χ) (hw : tcWidth G D ≤ k) :
    ∃ (m : ℕ) (That : SimpleGraph (Fin m)) (Xhat : Fin m → Finset (Fin n)) (ρ : Fin m)
      (Ls : LearningSequence n) (σ : Fin Ls.L → Fin m),
      IsEmptyBagRemoval D That Xhat ∧ (∀ t, (Xhat t).card ≤ k) ∧ Ls.L = m ∧
      Function.Bijective σ ∧
      (∀ i, Ls.F i = Xhat (σ i) ∧
        Ls.S i = (Finset.univ.filter fun s =>
          That.dist ρ s = That.dist ρ (σ i) + That.dist (σ i) s).biUnion Xhat ∧
        ∀ j, j ∈ Ls.I i ↔ That.Adj (σ i) (σ j) ∧ That.dist ρ (σ j) = That.dist ρ (σ i) + 1) ∧
      ∀ i, rr G χ Ls i ≤ χ ^ k ∧ Nat.clog d (rr G χ Ls i) ≤ k * max 1 (Nat.clog d χ) ∧
        aR d Ls (rr G χ Ls) i ≤
          k * (1 + (Finset.univ.sup fun j => (Ls.I j).card) * max 1 (Nat.clog d χ)) := by
  obtain ⟨m, That, Xhat, hE, hcard, hcutk⟩ := AgnosticTNS.Aux.R614.lemma_6_13 n k G D hn hw
  have hT := hE.1
  have hne := hE.2.1
  have hdisj := hE.2.2.1
  have hcov := hE.2.2.2.1
  obtain ⟨ρ, -⟩ := hcov ⟨0, by omega⟩
  have hm : 1 ≤ m := by have := ρ.isLt; omega
  set Ls := push (rsSeq hT ρ hm) Xhat hne hdisj hcov with hLs
  have hS : ∀ i : Fin Ls.L, Ls.S i = (Finset.univ.filter fun s =>
      That.dist ρ s = That.dist ρ (ord That ρ i) + That.dist (ord That ρ i) s).biUnion Xhat :=
    fun i => rfl
  have hF : ∀ i : Fin Ls.L, Ls.F i = Xhat (ord That ρ i) := by
    intro i
    show ({ord That ρ i} : Finset (Fin m)).biUnion Xhat = Xhat (ord That ρ i)
    exact Finset.singleton_biUnion
  have hI : ∀ i j : Fin Ls.L, j ∈ Ls.I i ↔
      That.Adj (ord That ρ i) (ord That ρ j) ∧
        That.dist ρ (ord That ρ j) = That.dist ρ (ord That ρ i) + 1 := by
    intro i j
    exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have hcut : ∀ i : Fin Ls.L, (cut G (Ls.S i)).card ≤ k := by
    intro i
    rw [hS i]
    set v := ord That ρ i
    by_cases hv : v = ρ
    · have : (Finset.univ.filter fun s =>
          That.dist ρ s = That.dist ρ v + That.dist v s).biUnion Xhat = Finset.univ := by
        rw [hv]
        ext u
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        obtain ⟨t, ht⟩ := hcov u
        exact ⟨t, by simp [SimpleGraph.dist_self], ht⟩
      rw [this, cut_univ']; simp
    · have hne0 : That.dist ρ v ≠ 0 := fun h0 => hv ((dist_zero_iff hT).1 h0).symm
      obtain ⟨p, hp, hdp⟩ := exists_pen hT (show That.dist ρ v = (That.dist ρ v - 1) + 1 by omega)
      have heq : (Finset.univ.filter fun s =>
          That.dist ρ s = That.dist ρ v + That.dist v s) = treeSide That p v := by
        ext u
        simp only [treeSide, Finset.mem_filter, Finset.mem_univ, true_and]
        exact subtree_eq_side hT ρ v p hp (by omega) u
      rw [heq]
      exact hcutk p v hp
  have hr : ∀ i : Fin Ls.L, rr G χ Ls i ≤ χ ^ k := fun i => pow_le_pow_right₀ hχ (hcut i)
  have hq : ∀ i : Fin Ls.L, Nat.clog d (rr G χ Ls i) ≤ k * max 1 (Nat.clog d χ) := fun i =>
    (Nat.clog_mono_right _ (hr i)).trans ((clog_pow_le d χ k hd).trans
      (Nat.mul_le_mul_left _ (le_max_right _ _)))
  refine ⟨m, That, Xhat, ρ, Ls, ord That ρ, hE, hcard, rfl,
    (ord That ρ).bijective, fun i => ⟨hF i, hS i, hI i⟩, fun i => ⟨hr i, hq i, ?_⟩⟩
  unfold aR
  rw [hF i]
  set M := max 1 (Nat.clog d χ)
  set b := Finset.univ.sup fun j => (Ls.I j).card
  have hsum : ∑ j ∈ Ls.I i, Nat.clog d (rr G χ Ls j) ≤ (Ls.I i).card * (k * M) := by
    simpa using Finset.sum_le_card_nsmul (Ls.I i) _ _ (fun j _ => hq j)
  have hb : (Ls.I i).card ≤ b := Finset.le_sup (f := fun j => (Ls.I j).card) (Finset.mem_univ i)
  have hX := hcard (ord That ρ i)
  have h2 : (Ls.I i).card * (k * M) ≤ b * (k * M) := Nat.mul_le_mul_right _ hb
  calc (Xhat (ord That ρ i)).card + ∑ j ∈ Ls.I i, Nat.clog d (rr G χ Ls j)
      ≤ k + b * (k * M) := by omega
    _ = k * (1 + b * M) := by ring
