-- Prove2me | solution 1 for ProjSchedTW.NetPresentValue.vertex_spanning_tree
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:53:33.846747+00:00
-- url     : https://prove2.me/submissions/6c2dcce4-42dc-4e13-8b71-7617cbf9ad5d

import Mathlib
import Definitions.hex_ef.hex_8f.Def_ProjSchedTW_NetPresentValue_Project
import Definitions.hex_8c.hex_92.Def_ProjSchedTW_NetPresentValue_Trees
set_option autoImplicit false
namespace ProjSchedTW.NetPresentValue
open Filter Topology
open Classical

variable {n : ℕ}

def Tt (P : Project n) (S : Fin (n + 2) → ℝ) (a b : Fin (n + 2)) : Prop :=
  (a, b) ∈ P.E ∧ S b - S a = (P.δ a b : ℝ)

lemma pert2 (P : Project n) (S : Fin (n + 2) → ℝ) (hS : S ∈ timeFeasibleSet P)
    (x : Fin (n + 2) → ℝ) (hx0 : x 0 = 0) (hz : ∀ i, S i = 0 → 0 ≤ x i)
    (ha : ∀ a b, Tt P S a b → x a ≤ x b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t < ε → S + t • x ∈ timeFeasibleSet P := by
  obtain ⟨hS0, hSnn, hSarc⟩ := hS
  have h : ∀ᶠ t in nhds (0:ℝ), 0 ≤ t → S + t • x ∈ timeFeasibleSet P := by
    have h2 : ∀ᶠ t in nhds (0:ℝ), ∀ i, 0 ≤ t → 0 ≤ S i + t * x i := by
      rw [Filter.eventually_all]
      intro i
      by_cases hi : S i = 0
      · exact Filter.Eventually.of_forall (fun t ht => by
          rw [hi]; have := hz i hi; simpa using mul_nonneg ht this)
      · have hpos' : 0 < S i := lt_of_le_of_ne (hSnn i) (Ne.symm hi)
        have hc : Continuous (fun t : ℝ => S i + t * x i) := by fun_prop
        have h0 : (0:ℝ) < S i + 0 * x i := by simpa using hpos'
        have := Filter.Tendsto.eventually_const_lt h0 (hc.tendsto 0)
        exact this.mono (fun t ht _ => ht.le)
    have h3 : ∀ᶠ t in nhds (0:ℝ), ∀ e ∈ P.E, 0 ≤ t →
        (P.δ e.1 e.2 : ℝ) ≤ (S e.2 + t * x e.2) - (S e.1 + t * x e.1) := by
      rw [Filter.eventually_all_finset]
      intro e he
      by_cases ht : S e.2 - S e.1 = (P.δ e.1 e.2 : ℝ)
      · exact Filter.Eventually.of_forall (fun t t0 => by
          have h5 := ha e.1 e.2 ⟨he, ht⟩
          nlinarith)
      · have hlt : (P.δ e.1 e.2 : ℝ) < S e.2 - S e.1 := lt_of_le_of_ne (hSarc e he) (Ne.symm ht)
        have hc : Continuous (fun t : ℝ => (S e.2 + t * x e.2) - (S e.1 + t * x e.1)) := by fun_prop
        have h0 : (P.δ e.1 e.2 : ℝ) < (S e.2 + 0 * x e.2) - (S e.1 + 0 * x e.1) := by simpa using hlt
        have := Filter.Tendsto.eventually_const_lt h0 (hc.tendsto 0)
        exact this.mono (fun t ht _ => ht.le)
    filter_upwards [h2, h3] with t a b t0
    exact ⟨by simp [hS0, hx0], fun i => by simpa using a i t0, fun e he => by simpa using b e he t0⟩
  obtain ⟨ε, hε, hεf⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨ε, hε, fun t t0 t1 => hεf (by rw [Real.dist_eq]; simpa [abs_of_nonneg t0] using t1) t0⟩

lemma walk_tight (P : Project n) (S : Fin (n + 2) → ℝ) (hS : S ∈ timeFeasibleSet P)
    {a i : Fin (n + 2)} {w : ℤ} (h : WalkLength P a i w) (ha : a = 0) :
    0 ≤ S i - (w : ℝ) ∧ (S i - (w : ℝ) ≤ 0 → Relation.ReflTransGen (Tt P S) 0 i) := by
  induction h with
  | refl => subst ha; simp [hS.1]; exact Relation.ReflTransGen.refl
  | @step j l w hw he ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hs := hS.2.2 (j, l) he
    simp only at hs
    push_cast
    refine ⟨by linarith, fun hle => ?_⟩
    have e1 : S j - (w : ℝ) ≤ 0 := by linarith
    have e2 : S l - S j = (P.δ j l : ℝ) := by linarith
    exact (ih2 e1).tail ⟨he, e2⟩

lemma zero_reach (P : Project n) (S : Fin (n + 2) → ℝ) (hS : S ∈ timeFeasibleSet P)
    (hreach : ∀ i : Fin (n + 2), ∃ w : ℤ, 0 ≤ w ∧ WalkLength P 0 i w) (i : Fin (n + 2))
    (hi : S i = 0) : Relation.ReflTransGen (Tt P S) 0 i := by
  obtain ⟨w, hw, hwl⟩ := hreach i
  have := (walk_tight P S hS hwl rfl).2
  apply this
  have : (0:ℝ) ≤ w := by exact_mod_cast hw
  linarith

lemma dreach (P : Project n) (S : Fin (n + 2) → ℝ)
    (hreach : ∀ i : Fin (n + 2), ∃ w : ℤ, 0 ≤ w ∧ WalkLength P 0 i w)
    (hm : Minimal (· ∈ timeFeasibleSet P) S) :
    ∀ j, Relation.ReflTransGen (Tt P S) 0 j := by
  by_contra hcon
  push Not at hcon
  obtain ⟨j0, hj0⟩ := hcon
  have hS := hm.1
  let x : Fin (n + 2) → ℝ := fun i => if Relation.ReflTransGen (Tt P S) 0 i then 0 else -1
  obtain ⟨ε, hε, hf⟩ := pert2 P S hS x (by simp only [x]; rw [if_pos Relation.ReflTransGen.refl])
    (fun i hi => by simp [x, zero_reach P S hS hreach i hi])
    (fun a b h => by
      by_cases ha : Relation.ReflTransGen (Tt P S) 0 a
      · have hb : Relation.ReflTransGen (Tt P S) 0 b := ha.tail h
        simp [x, ha, hb]
      · by_cases hb : Relation.ReflTransGen (Tt P S) 0 b <;> simp [x, ha, hb])
  have hmem := hf (ε/2) (by linarith) (by linarith)
  have hxle : ∀ i, x i ≤ 0 := fun i => by simp only [x]; split_ifs <;> norm_num
  have := hm.2 hmem (fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hxle i])
  have h2 := this j0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, if_neg hj0] at h2
  linarith

lemma ureach (P : Project n) (S : Fin (n + 2) → ℝ)
    (hreach : ∀ i : Fin (n + 2), ∃ w : ℤ, 0 ≤ w ∧ WalkLength P 0 i w)
    (hS : S ∈ (timeFeasibleSet P).extremePoints ℝ) :
    ∀ j, Relation.ReflTransGen (fun a b => Tt P S a b ∨ Tt P S b a) 0 j := by
  by_contra hcon
  push Not at hcon
  obtain ⟨j0, hj0⟩ := hcon
  have hT := hS.1
  set R := fun a b => Tt P S a b ∨ Tt P S b a with hR
  let x : Fin (n + 2) → ℝ := fun i => if Relation.ReflTransGen R 0 i then 0 else 1
  have hz : ∀ i, S i = 0 → Relation.ReflTransGen R 0 i := fun i hi =>
    Relation.ReflTransGen.mono (r := Tt P S) (p := R) (fun a b h => Or.inl h) _ _ (zero_reach P S hT hreach i hi)
  obtain ⟨ε1, hε1, hf1⟩ := pert2 P S hT x (by simp only [x]; rw [if_pos Relation.ReflTransGen.refl])
    (fun i hi => by simp [x, hz i hi])
    (fun a b h => by
      by_cases ha : Relation.ReflTransGen R 0 a
      · have hb : Relation.ReflTransGen R 0 b := ha.tail (Or.inl h)
        simp [x, ha, hb]
      · have hb : ¬ Relation.ReflTransGen R 0 b := fun hb => ha (hb.tail (Or.inr h))
        simp [x, ha, hb])
  obtain ⟨ε2, hε2, hf2⟩ := pert2 P S hT (-x) (by simp only [x, Pi.neg_apply]; rw [if_pos Relation.ReflTransGen.refl]; simp)
    (fun i hi => by simp [x, hz i hi])
    (fun a b h => by
      by_cases ha : Relation.ReflTransGen R 0 a
      · have hb : Relation.ReflTransGen R 0 b := ha.tail (Or.inl h)
        simp [x, ha, hb]
      · by_cases hb : Relation.ReflTransGen R 0 b
        · have : Relation.ReflTransGen R 0 a := hb.tail (Or.inr h)
          exact absurd this ha
        · simp [x, ha, hb])
  set t := min ε1 ε2 / 2 with ht
  have htp : 0 < t := by have := lt_min hε1 hε2; rw [ht]; linarith
  have hm1 : t < ε1 := by have := min_le_left ε1 ε2; rw [ht]; linarith [lt_min hε1 hε2]
  have hm2 : t < ε2 := by have := min_le_right ε1 ε2; rw [ht]; linarith [lt_min hε1 hε2]
  have y1 := hf1 t htp.le hm1
  have y2 := hf2 t htp.le hm2
  have hmid : S ∈ openSegment ℝ (S + t • x) (S + t • (-x)) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    ring
  have := hS.2 y1 y2 hmid
  have h2 := congrFun this j0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, if_neg hj0] at h2
  linarith

lemma conn_of {m : ℕ} (EG : Finset (Fin (m + 2) × Fin (m + 2))) (d : Fin (m + 2) → ℕ)
    (par : Fin (m + 2) → Fin (m + 2))
    (h : ∀ j, j ≠ 0 → d (par j) < d j ∧ ((par j, j) ∈ EG ∨ (j, par j) ∈ EG)) :
    (SimpleGraph.fromRel (fun a b => (a, b) ∈ EG)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun j => ?_⟩
  induction' hd : d j using Nat.strong_induction_on with k ih generalizing j
  by_cases hj : j = 0
  · subst hj; exact SimpleGraph.Reachable.refl _
  · obtain ⟨hlt, hmem⟩ := h j hj
    have hr : (SimpleGraph.fromRel (fun a b => (a, b) ∈ EG)).Reachable 0 (par j) :=
      ih (d (par j)) (by omega) (par j) rfl
    have hadj : (SimpleGraph.fromRel (fun a b => (a, b) ∈ EG)).Adj (par j) j := by
      rw [SimpleGraph.fromRel_adj]
      refine ⟨?_, hmem⟩
      intro heq; rw [heq] at hlt; omega
    exact hr.trans hadj.reachable

lemma zero_of_conn {m : ℕ} (EG : Finset (Fin (m + 2) × Fin (m + 2)))
    (hc : (SimpleGraph.fromRel (fun a b => (a, b) ∈ EG)).Connected) (x : Fin (m + 2) → ℝ)
    (hx0 : x 0 = 0) (hx : ∀ e ∈ EG, x e.2 - x e.1 = 0) : ∀ j, x j = 0 := by
  intro j
  have hr := hc.preconnected 0 j
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hx0
  | tail _ hbc ih =>
    rename_i b c
    rw [SimpleGraph.fromRel_adj] at hbc
    rcases hbc.2 with h | h
    · have := hx _ h; simp only at this; linarith
    · have := hx _ h; simp only at this; linarith

def reachN {V : Type} (Adj : V → V → Prop) (r : V) : ℕ → V → Prop
  | 0, j => j = r
  | k + 1, j => reachN Adj r k j ∨ ∃ i, reachN Adj r k i ∧ Adj i j

lemma reachN_mono {V : Type} (Adj : V → V → Prop) (r : V) {k m : ℕ} (h : k ≤ m) {j : V}
    (hj : reachN Adj r k j) : reachN Adj r m j := by
  induction m, h using Nat.le_induction with
  | base => exact hj
  | succ m _ ih => exact Or.inl ih

lemma reachN_ex {V : Type} (Adj : V → V → Prop) (r : V) {j : V}
    (h : Relation.ReflTransGen Adj r j) : ∃ k, reachN Adj r k j := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, Or.inr ⟨_, hk, hbc⟩⟩

lemma bfs {V : Type} (Adj : V → V → Prop) (r : V) (hr : ∀ j, Relation.ReflTransGen Adj r j) :
    ∃ d : V → ℕ, ∀ j, j ≠ r → ∃ i, Adj i j ∧ d i < d j := by
  have hex : ∀ j, ∃ k, reachN Adj r k j := fun j => reachN_ex Adj r (hr j)
  refine ⟨fun j => Nat.find (hex j), fun j hj => ?_⟩
  have hs := Nat.find_spec (hex j)
  generalize hm : Nat.find (hex j) = m at hs
  cases m with
  | zero => exact absurd hs hj
  | succ m =>
    have hnot : ¬ reachN Adj r m j := by
      have := Nat.find_min (hex j) (m := m) (by omega)
      exact this
    rcases hs with h | ⟨i, hi, hadj⟩
    · exact absurd h hnot
    · refine ⟨i, hadj, ?_⟩
      have : Nat.find (hex i) ≤ m := Nat.find_min' (hex i) hi
      show Nat.find (hex i) < Nat.find (hex j)
      omega


lemma finish (P : Project n) (S : Fin (n + 2) → ℝ) (hS : S ∈ timeFeasibleSet P)
    (EG : Finset (Fin (n + 2) × Fin (n + 2)))
    (hc : (SimpleGraph.fromRel (fun a b => (a, b) ∈ EG)).Connected)
    (ht : ∀ e ∈ EG, Tt P S e.1 e.2) :
    ProjSchedTW.StableSchedules.UniquelySolves P.δ EG S := by
  refine ⟨⟨hS.1, fun e he => (ht e he).2⟩, fun T hT => ?_⟩
  have := zero_of_conn EG hc (T - S) (by simp [hT.1, hS.1]) (fun e he => by
    simp only [Pi.sub_apply]
    have h1 := hT.2 e he
    have h2 := (ht e he).2
    linarith)
  funext j
  have := this j
  simp only [Pi.sub_apply] at this
  linarith

lemma card_idx {m : ℕ} (e : Fin (m + 2) → Fin (m + 2) × Fin (m + 2))
    (hinj : Set.InjOn e {j | j ≠ 0}) :
    ((Finset.univ.filter (fun j : Fin (m + 2) => j ≠ 0)).image e).card = m + 1 := by
  rw [Finset.card_image_of_injOn (by simpa using hinj)]
  rw [Finset.filter_ne' , Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

lemma tree_exists (P : Project n) (S : Fin (n + 2) → ℝ) (hS : S ∈ timeFeasibleSet P)
    (hr : ∀ j, Relation.ReflTransGen (fun a b => Tt P S a b ∨ Tt P S b a) 0 j) :
    ∃ EG : Finset (Fin (n + 2) × Fin (n + 2)),
        EG ⊆ P.E ∧ ProjSchedTW.StableSchedules.IsSpanningTree EG ∧
        ProjSchedTW.StableSchedules.UniquelySolves P.δ EG S := by
  obtain ⟨d, hd⟩ := bfs _ 0 hr
  choose! par hpar using hd
  let e : Fin (n + 2) → Fin (n + 2) × Fin (n + 2) :=
    fun j => if Tt P S (par j) j then (par j, j) else (j, par j)
  have he : ∀ j, j ≠ 0 → Tt P S (e j).1 (e j).2 := by
    intro j hj
    by_cases h : Tt P S (par j) j
    · simp only [e, if_pos h]; exact h
    · simp only [e, if_neg h]; exact ((hpar j hj).1).resolve_left h
  have hinj : Set.InjOn e {j | j ≠ 0} := by
    intro j hj j' hj' hee
    have h1 := (hpar j hj).2
    have h2 := (hpar j' hj').2
    simp only [e] at hee
    split_ifs at hee with c1 c2 c2 <;> simp only [Prod.mk.injEq] at hee
    · exact hee.2
    · have e1 := congrArg d hee.1
      have e2 := congrArg d hee.2
      omega
    · have e1 := congrArg d hee.1
      have e2 := congrArg d hee.2
      omega
    · exact hee.1
  have hmem : ∀ j, j ≠ 0 → e j ∈ (Finset.univ.filter (fun j : Fin (n + 2) => j ≠ 0)).image e :=
    fun j hj => Finset.mem_image_of_mem _ (by simpa using hj)
  have hc := conn_of ((Finset.univ.filter (fun j : Fin (n + 2) => j ≠ 0)).image e) d par
    (fun j hj => ⟨(hpar j hj).2, by
      have := hmem j hj
      by_cases h : Tt P S (par j) j
      · left; simp only [e, if_pos h] at this; exact this
      · right; simp only [e, if_neg h] at this; exact this⟩)
  have ht : ∀ x ∈ (Finset.univ.filter (fun j : Fin (n + 2) => j ≠ 0)).image e,
      Tt P S x.1 x.2 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    exact he j (by simpa using hj)
  exact ⟨_, fun x hx => (ht x hx).1, ⟨card_idx e hinj, hc⟩, finish P S hS _ hc ht⟩


lemma outtree_exists (P : Project n) (S : Fin (n + 2) → ℝ) (hS : S ∈ timeFeasibleSet P)
    (hr : ∀ j, Relation.ReflTransGen (fun a b => Tt P S a b) 0 j) :
    ∃ EG : Finset (Fin (n + 2) × Fin (n + 2)),
        EG ⊆ P.E ∧ ProjSchedTW.StableSchedules.IsSpanningOuttree 0 EG ∧
        ProjSchedTW.StableSchedules.UniquelySolves P.δ EG S := by
  obtain ⟨d, hd⟩ := bfs _ 0 hr
  choose! par hpar using hd
  let e : Fin (n + 2) → Fin (n + 2) × Fin (n + 2) := fun j => (par j, j)
  have hinj : Set.InjOn e {j | j ≠ 0} := by
    intro j hj j' hj' hee
    simp only [e, Prod.mk.injEq] at hee
    exact hee.2
  have hc := conn_of ((Finset.univ.filter (fun j : Fin (n + 2) => j ≠ 0)).image e) d par
    (fun j hj => ⟨(hpar j hj).2, Or.inl (Finset.mem_image_of_mem _ (by simpa using hj))⟩)
  have ht : ∀ x ∈ (Finset.univ.filter (fun j : Fin (n + 2) => j ≠ 0)).image e,
      Tt P S x.1 x.2 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    exact (hpar j (by simpa using hj)).1
  refine ⟨_, fun x hx => (ht x hx).1, ⟨⟨card_idx e hinj, hc⟩, ?_⟩, finish P S hS _ hc ht⟩
  intro j
  induction' hd : d j using Nat.strong_induction_on with k ih generalizing j
  by_cases hj : j = 0
  · subst hj; exact Relation.ReflTransGen.refl
  · have h1 := ih (d (par j)) (by have := (hpar j hj).2; omega) (par j) rfl
    exact h1.tail (Finset.mem_image_of_mem _ (by simpa using hj))

theorem main {n : ℕ} (P : Project n)
    (hreach : ∀ i : Fin (n + 2), ∃ w : ℤ, 0 ≤ w ∧ WalkLength P 0 i w)
    (S : Fin (n + 2) → ℝ) (hS : S ∈ (timeFeasibleSet P).extremePoints ℝ) :
    (∃ EG : Finset (Fin (n + 2) × Fin (n + 2)), EG ⊆ P.E ∧ ProjSchedTW.StableSchedules.IsSpanningTree EG ∧
      ProjSchedTW.StableSchedules.UniquelySolves P.δ EG S) ∧
    (Minimal (· ∈ timeFeasibleSet P) S →
      ∃ EG : Finset (Fin (n + 2) × Fin (n + 2)), EG ⊆ P.E ∧ ProjSchedTW.StableSchedules.IsSpanningOuttree 0 EG ∧
        ProjSchedTW.StableSchedules.UniquelySolves P.δ EG S) :=
  ⟨tree_exists P S hS.1 (ureach P S hreach hS),
   fun hm => outtree_exists P S hm.1 (dreach P S hreach hm)⟩

end ProjSchedTW.NetPresentValue

theorem solution {n : ℕ} (P : ProjSchedTW.NetPresentValue.Project n)
    (hreach : ∀ i : Fin (n + 2), ∃ w : ℤ, 0 ≤ w ∧ ProjSchedTW.NetPresentValue.WalkLength P 0 i w)
    (S : Fin (n + 2) → ℝ) (hS : S ∈ (ProjSchedTW.NetPresentValue.timeFeasibleSet P).extremePoints ℝ) :
    (∃ EG : Finset (Fin (n + 2) × Fin (n + 2)), EG ⊆ P.E ∧ ProjSchedTW.StableSchedules.IsSpanningTree EG ∧
      ProjSchedTW.StableSchedules.UniquelySolves P.δ EG S) ∧
    (Minimal (· ∈ ProjSchedTW.NetPresentValue.timeFeasibleSet P) S →
      ∃ EG : Finset (Fin (n + 2) × Fin (n + 2)), EG ⊆ P.E ∧ ProjSchedTW.StableSchedules.IsSpanningOuttree 0 EG ∧
        ProjSchedTW.StableSchedules.UniquelySolves P.δ EG S) :=
  ProjSchedTW.NetPresentValue.main P hreach S hS
