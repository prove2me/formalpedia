-- Prove2me | solution 1 for WangZeng2026.lower_construction
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:45:56.994135+00:00
-- url     : https://prove2.me/submissions/f7153b9c-de50-4dd7-9abd-60e55d0045aa

import Definitions.hex_29.hex_fb.Def_WangZeng2026_Defs
import Mathlib

open WangZeng2026 Finset Relation

namespace SplitLower

noncomputable section
open Classical

variable {g n : ℕ} [NeZero g]

-- Level i records possible colours i steps ahead. The root colour may not recur.
private abbrev Label (g n : ℕ) [NeZero g] :=
  {s : Fin g → Finset (Fin n) // (s 0).Nonempty ∧ (∀ i, #(s i) ≤ g ^ i.val) ∧
    ∀ i : Fin g, 0 < i.val → ∀ c ∈ s 0, c ∉ s i}

private def Arc (x y : Label g n) :=
  ∀ i j : Fin g, j.val = i.val + 1 → y.val i ⊆ x.val j

private theorem noRepeat (f : ℕ → Label g n) (hf : ∀ i, Arc (f i) (f (i+1))) :
    Function.Injective (fun i : Fin g => f i.val) := by
  have shift (i d : ℕ) (hd : d < g) : (f (i+d)).val 0 ⊆ (f i).val ⟨d, hd⟩ := by
    induction d generalizing i with
    | zero => simp
    | succ d ih =>
      rw [show i + d.succ = i + 1 + d by omega]
      exact (ih (i+1) (by omega)).trans (hf i ⟨d, by omega⟩ ⟨_, hd⟩ rfl)
  have ne (i j : Fin g) (h : i < j) : f i.val ≠ f j.val := by
    intro heq
    obtain ⟨c, hc⟩ := (f i.val).property.1
    have hs := shift i.val (j.val - i.val) (by omega)
    rw [Nat.add_sub_of_le (show i.val ≤ j.val from h.le), ← heq] at hs
    exact (f i.val).property.2.2 ⟨_, by omega⟩ (by dsimp; omega) c hc (hs hc)
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (ne i j hij h).elim
  · exact hij
  · exact (ne j i hij h.symm).elim

private def used (x : Label g n) : Finset (Fin n) := univ.biUnion x.val

private theorem used_size (x : Label g n) : #(used x) ≤ g * g ^ g := by
  simpa [used] using card_biUnion_le_card_mul univ x.val (g ^ g)
    (fun i _ => (x.property.2.1 i).trans (Nat.pow_le_pow_right (NeZero.pos g) i.isLt.le))

private def word (p : Fin g ↪ Fin n) : Label g n :=
  ⟨fun i => {p i}, singleton_nonempty _, fun _ => by
    rw [card_singleton]; exact Nat.succ_le_of_lt (pow_pos (NeZero.pos g) _), by
    intro i hi c hc h
    have he := p.injective ((mem_singleton.mp h).symm.trans (mem_singleton.mp hc))
    exact hi.ne (by rw [he]; rfl)⟩

-- Prepend a fresh word, one colour at a time, dropping the last level each time.
private theorem prepend (p : Fin g ↪ Fin n) (x : Label g n)
    (fresh : ∀ i, p i ∉ used x) : ReflTransGen Arc (word p) x := by
  let row (t : ℕ) (_ : t ≤ g) (i : Fin g) : Finset (Fin n) :=
    if h : t + i.val < g then {p ⟨t + i.val, h⟩}
    else x.val ⟨t + i.val - g, by omega⟩
  have valid (t : ℕ) (ht : t ≤ g) : ∃ u : Label g n, u.val = row t ht := by
    by_cases he : t = g
    · subst t
      refine ⟨x, ?_⟩
      funext i
      simp [row]
    have lt : t < g := by omega
    have root : row t ht 0 = {p ⟨t, lt⟩} := by simp [row, lt]
    refine ⟨⟨row t ht, ?_, ?_, ?_⟩, rfl⟩
    · rw [root]; exact singleton_nonempty _
    · intro i
      dsimp [row]
      split
      · rw [card_singleton]; exact Nat.succ_le_of_lt (pow_pos (NeZero.pos g) _)
      · exact (x.property.2.1 _).trans (Nat.pow_le_pow_right (NeZero.pos g) (by dsimp; omega))
    · intro i hi c hc h
      rw [root, mem_singleton] at hc
      subst c
      dsimp [row] at h
      split at h
      · have := congrArg Fin.val (p.injective (mem_singleton.mp h))
        dsimp at this; omega
      · exact fresh ⟨t, lt⟩ (mem_biUnion.mpr ⟨_, mem_univ _, h⟩)
  choose u hu using valid
  have walk (t : ℕ) (ht : t ≤ g) : ReflTransGen Arc (word p) (u t ht) := by
    induction t with
    | zero =>
      have he : word p = u 0 ht := by
        apply Subtype.ext
        rw [hu]
        funext i
        simp [word, row, i.isLt]
      rw [he]
    | succ t ih =>
      apply (ih (by omega)).tail
      intro i j hij
      rw [hu, hu]
      have h : t + 1 + i.val = t + j.val := by omega
      simp only [row, h, Subset.rfl]
  have hx : u g le_rfl = x := by
    apply Subtype.ext
    rw [hu]
    funext i
    simp [row]
  exact hx ▸ walk g le_rfl

private theorem reachAll (space : 2 * (g * g ^ g) + g ≤ n)
    (p : Fin g ↪ Fin n) (x : Label g n) : ReflTransGen Arc (word p) x := by
  let s := used x ∪ used (word p)
  have hs : #s ≤ 2 * (g * g ^ g) := by
    have := card_union_le (used x) (used (word p))
    dsimp [s]; have := used_size x; have := used_size (word p); omega
  obtain ⟨q, hq⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin g) (s := univ \ s) (by
      apply le_trans _ (le_card_sdiff _ _)
      simp only [card_univ, Fintype.card_fin]; omega)
  have hf (i : Fin g) : q i ∉ s := (mem_sdiff.mp (hq ⟨i, rfl⟩)).2
  refine (prepend p (word q) ?_).trans (prepend q x fun i h => hf i (mem_union_left _ h))
  intro i hi
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp hi
  have he : p i = q j := mem_singleton.mp hj
  apply hf j
  rw [← he]
  exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_singleton_self _⟩)

-- A fresh root above the union of the shifted labels is a common predecessor.
private theorem predecessor (space : g * (g * g ^ g) < n) (f : Fin g → Label g n) :
    ∃ x, ∀ i, Arc x (f i) := by
  obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card
    (s := univ.biUnion fun i => used (f i)) (t := univ) (by
      apply lt_of_le_of_lt (card_biUnion_le_card_mul _ _ (g * g ^ g) (fun i _ => used_size (f i)))
      simpa using space)
  let r (j : Fin g) := if h : j.val = 0 then ({c} : Finset (Fin n))
    else univ.biUnion fun i => (f i).val ⟨j.val-1, by omega⟩
  have root : r 0 = {c} := by simp [r]
  refine ⟨⟨r, ?_, ?_, ?_⟩, ?_⟩
  · rw [root]; exact singleton_nonempty _
  · intro j
    dsimp [r]
    split
    · rw [card_singleton]; exact Nat.succ_le_of_lt (pow_pos (NeZero.pos g) _)
    · apply le_trans (card_biUnion_le_card_mul _ _ (g ^ (j.val-1))
        (fun i _ => (f i).property.2.1 _))
      rw [card_univ, Fintype.card_fin, ← pow_succ', Nat.sub_add_cancel (by omega)]
  · intro j hj a ha h
    rw [root, mem_singleton] at ha
    subst a
    dsimp [r] at h
    split at h
    · omega
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
      exact hc (mem_biUnion.mpr ⟨i, mem_univ _, mem_biUnion.mpr ⟨_, mem_univ _, hi⟩⟩)
  · intro i j l he a ha
    change a ∈ r l
    simp only [r, he, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
    exact mem_biUnion.mpr ⟨i, mem_univ _, ha⟩

private structure Frame (g : ℕ) (A : Type) where
  E : A → A → Prop
  step : A → A
  cycle : Fin g ↪ A
  step_arc : ∀ a, E a (step a)
  turn : ∀ i, step (cycle i) = cycle (finRotate g i)
  loopless : ∀ a, ¬ E a a
  distinct : ∀ f : ℕ → A, (∀ i, E (f i) (f (i+1))) →
    Function.Injective (fun i : Fin g => f i.val)
  cover : ∀ f : Fin g → A, ∃ a, ∀ i, E a (f i)
  spread : ∀ P : A → Prop, (∃ a, P a) → (∀ a b, P a → E a b → P b) → ∀ a, P a

private theorem frame (hg : 2 ≤ g) :
    ∃ A : Type, ∃ _ : Fintype A, Nonempty (Frame g A) := by
  let n := (g + 2) * (g * g ^ g) + g
  have space : 2 * (g * g ^ g) + g ≤ n := by dsimp [n]; rw [Nat.add_mul]; omega
  have more : g * (g * g ^ g) < n := by dsimp [n]; rw [Nat.add_mul]; omega
  let p (i : Fin g) : Fin g ↪ Fin n :=
    ⟨fun j => ⟨(i + j).val, (i + j).isLt.trans_le (by omega)⟩,
      fun a b h => add_left_cancel (show i+a = i+b from Fin.ext (congrArg (@Fin.val n) h))⟩
  let z := word (p 0)
  let A := {x : Label g n // ReflTransGen Arc x z}
  let E (a b : A) := Arc a.val b.val
  let c (i : Fin g) : A := ⟨word (p i), reachAll space (p i) z⟩
  have inj : Function.Injective c := by
    intro i j he
    have h : ({p i 0} : Finset (Fin n)) = {p j 0} :=
      congrArg (fun a : A => a.val.val 0) he
    apply Fin.ext
    have he' : (i + 0).val = (j + 0).val := congrArg (@Fin.val n) (singleton_inj.mp h)
    simpa using he'
  have turn (i : Fin g) : E (c i) (c (finRotate g i)) := by
    intro j l hj
    have hl : l = j + 1 := by
      apply Fin.ext
      rw [Fin.val_add_one_of_lt' (i := j) (by omega)]
      exact hj
    change ({p (finRotate g i) j} : Finset (Fin n)) ⊆ {p i l}
    simp [hl, p, add_assoc, add_comm 1 j]; rfl
  have spread (P : A → Prop) (hP : ∃ a, P a)
      (h : ∀ a b, P a → E a b → P b) (a : A) : P a := by
    obtain ⟨b, hb⟩ := hP
    have go (x : Label g n) (hx : ReflTransGen Arc b.val x) :
        ∀ h' : ReflTransGen Arc x z, P ⟨x, h'⟩ := by
      induction hx with
      | refl => exact fun _ => hb
      | @tail u v _ e ih =>
        intro hv
        exact h ⟨u, hv.head e⟩ ⟨v, hv⟩ (ih (hv.head e)) e
    exact go a.val (b.property.trans (reachAll space (p 0) a.val)) a.property
  have no (a : A) (ha : E a a) : False := by
    obtain ⟨t, ht⟩ := a.val.property.1
    exact a.val.property.2.2 ⟨1, hg⟩ Nat.zero_lt_one t ht (ha 0 ⟨1, hg⟩ rfl ht)
  have next (a : A) : ∃ b, E a b := by
    by_contra! h
    have eq := spread (fun b => a = b) ⟨a, rfl⟩ (by
      rintro _ b rfl he
      exact (h b he).elim)
    exact no _ ((eq (c (finRotate g 0))).symm.trans (eq (c 0)) ▸ turn 0)
  choose s hs using next
  let step (a : A) := if h : ∃ i, c i = a then c (finRotate g h.choose) else s a
  refine ⟨A, inferInstance, ⟨⟨E, step, ⟨c, inj⟩, ?_, ?_, no, ?_, ?_, spread⟩⟩⟩
  · intro a
    dsimp [step]
    split
    · rename_i h
      exact Eq.mp (congrArg (fun b => E b (c (finRotate g h.choose))) h.choose_spec) (turn h.choose)
    · exact hs a
  · intro i
    change step (c i) = c _
    have h : ∃ j, c j = c i := ⟨i, rfl⟩
    unfold step
    rw [dif_pos h, inj h.choose_spec]
  · intro f hf i j he
    exact noRepeat (fun t => (f t).val) hf (congrArg Subtype.val he)
  · intro f
    obtain ⟨x, hx⟩ := predecessor more (fun i => (f i).val)
    exact ⟨⟨x, (f 0).property.head (hx 0)⟩, hx⟩

variable {A V : Type} {m d k : ℕ}

-- Every list of m distinct entries at adjacent labels gets a test stage.
omit [NeZero g] in
private theorem schedule [Fintype A] (F : Frame g A) (hmd : m ≤ d) :
    ∃ (N : ℕ) (t : A → ℕ → (Fin m ↪ A × Fin d)),
      (∀ a s i, F.E a (t a s i).1) ∧
      (∀ a i, t a 0 i = (F.step a, Fin.castLE hmd i)) ∧
      ∀ a (p : Fin m ↪ A × Fin d), (∀ i, F.E a (p i).1) →
        ∃ s, s ≤ N ∧ t a s = p := by
  let T := Fin m ↪ A × Fin d
  let N := Fintype.card T
  let e := Fintype.equivFin T
  let defaultTest (a : A) : T :=
    ⟨fun i => (F.step a, Fin.castLE hmd i),
      fun _ _ h => Fin.ext (congrArg (fun z : A × Fin d => z.2.val) h)⟩
  let t (a : A) (s : ℕ) : T :=
    if h : 0 < s ∧ s ≤ N then
      let p := e.symm ⟨s-1, by change s-1 < N; omega⟩
      if ∀ i, F.E a (p i).1 then p else defaultTest a
    else defaultTest a
  refine ⟨N, t, ?_, ?_, ?_⟩
  · intro a s i
    dsimp [t]
    split
    · split
      · rename_i h; exact h i
      · exact F.step_arc a
    · exact F.step_arc a
  · intro a i
    simp [t, defaultTest]; rfl
  · intro a p hp
    have h : (e p).val + 1 ≤ N := (e p).isLt
    refine ⟨_, h, ?_⟩
    simp [t, h, hp]

private def Thick (out : V → Finset V) (R : V → Prop) (k : ℕ) : Prop :=
  ∀ v, R v → ∀ s : Finset V, #s < k → ∃ w ∈ out v, R w ∧ w ∉ s

private def Meets (out : V → Finset V) (g k : ℕ) : Prop :=
  ∀ B : V → Prop, (∃ v, B v) → (∀ v, B v → ∃ w ∈ out v, B w) →
    (∃ p : Fin g ↪ V, ∀ i, B (p i)) ∧
    ∀ R : V → Prop, (∃ v, R v) → Thick out R k → ∃ v, B v ∧ R v

omit [NeZero g] in
private theorem build [Fintype A] (F : Frame g A) (hm : 0 < m) (hmg : m ≤ g)
    (hmk : m < k) (hd : d = k - 1 + m) :
    ∃ V : Type, ∃ _ : Fintype V, ∃ (out : V → Finset V) (c : Fin g ↪ V),
      (∀ v, v ∉ out v) ∧ (∀ v, #(out v) = d) ∧
      (∀ i, c (finRotate g i) ∈ out (c i)) ∧ Meets out g k := by
  have hmd : m ≤ d := by omega
  have hkd : k - 1 ≤ d := by omega
  obtain ⟨N, t, te, t0, allTests⟩ := schedule F hmd
  let T := A × Fin d
  let V := T × Fin (N+2)
  let start : T ↪ V := ⟨fun p => (p, 0), fun _ _ h => congrArg Prod.fst h⟩
  let jump (a : A) (s : ℕ) := univ.map ((t a s).trans start)
  let forward (a : A) (s : Fin (N+2)) : Fin (k-1) ↪ V :=
    ⟨fun i => ((a, Fin.castLE hkd i), s),
      fun _ _ h => Fin.ext (congrArg (fun z : V => z.1.2.val) h)⟩
  let last (a : A) : Fin d ↪ V :=
    ⟨fun i => start (F.step a, i), fun _ _ h => congrArg (fun z : V => z.1.2) h⟩
  -- k-1 edges continue the chain, m edges jump to entries. The final stage only jumps.
  let out (v : V) : Finset V := if h : v.2.val ≤ N then
      jump v.1.1 v.2.val ∪ univ.map (forward v.1.1 ⟨v.2.val + 1, by omega⟩)
    else univ.map (last v.1.1)
  have classify (v w : V) (hw : w ∈ out v) :
      (w.1.1 = v.1.1 ∧ v.2 < w.2) ∨ (w = start w.1 ∧ F.E v.1.1 w.1.1) := by
    dsimp [out] at hw
    split at hw
    · rcases mem_union.mp hw with hj | hf
      · obtain ⟨i, _, rfl⟩ := mem_map.mp hj
        exact .inr ⟨rfl, te _ _ _⟩
      · obtain ⟨i, _, rfl⟩ := mem_map.mp hf
        exact .inl ⟨rfl, Nat.lt_succ_self _⟩
    · obtain ⟨i, _, rfl⟩ := mem_map.mp hw
      exact .inr ⟨rfl, F.step_arc _⟩
  let zero : Fin m := ⟨0, hm⟩
  let c : Fin g ↪ V :=
    ⟨fun i => start (F.cycle i, Fin.castLE hmd zero),
      fun _ _ h => F.cycle.injective (congrArg (fun z : V => z.1.1) h)⟩
  refine ⟨V, inferInstance, out, c, ?_, ?_, ?_, ?_⟩
  · intro v h
    rcases classify v v h with h' | h'
    · exact lt_irrefl _ h'.2
    · exact F.loopless _ h'.2
  · intro v
    dsimp [out]
    split
    · rw [card_union_of_disjoint]
      · simp only [jump, card_map, card_univ, Fintype.card_fin]
        omega
      · apply disjoint_left.mpr
        intro w hw hw'
        obtain ⟨i, _, rfl⟩ := mem_map.mp hw
        obtain ⟨j, _, hj⟩ := mem_map.mp hw'
        exact Nat.succ_ne_zero _ (congrArg (fun z : V => z.2.val) hj)
    · simp
  · intro i
    unfold out
    rw [dif_pos (show (c i).2.val ≤ N from Nat.zero_le _)]
    apply mem_union_left _
    refine mem_map.mpr ⟨zero, mem_univ _, ?_⟩
    change start (t (F.cycle i) 0 zero) = start (F.cycle (finRotate g i), _)
    rw [t0, F.turn]
  · intro B hB succB
    -- The last blue stage of each visited block sends a blue edge to another entry.
    have exitB (v : V) (hv : B v) :
        ∃ w : T, B (start w) ∧ F.E v.1.1 w.1 := by
      let S := univ.filter fun w : V => B w ∧ w.1.1 = v.1.1
      obtain ⟨u, hu, maxu⟩ := S.exists_max_image Prod.snd
        ⟨v, mem_filter.mpr ⟨mem_univ _, hv, rfl⟩⟩
      obtain ⟨huB, he⟩ := (mem_filter.mp hu).2
      obtain ⟨w, hw, hwB⟩ := succB u huB
      rcases classify u w hw with h | h
      · exact (not_lt_of_ge (maxu w (mem_filter.mpr ⟨mem_univ _, hwB, h.1.trans he⟩)) h.2).elim
      · exact ⟨w.1, h.1 ▸ hwB, he ▸ h.2⟩
    let U := {p : T // B (start p)}
    obtain ⟨v, hv⟩ := hB
    obtain ⟨p, hp, _⟩ := exitB v hv
    have next (u : U) : ∃ w : U, F.E u.val.1 w.val.1 := by
      obtain ⟨w, hw, e⟩ := exitB _ u.property
      exact ⟨⟨w, hw⟩, e⟩
    choose f hf using next
    let walk (i : ℕ) := (f^[i] (⟨p, hp⟩ : U)).val
    have edge (i : ℕ) : F.E (walk i).1 (walk (i+1)).1 := by
      simp only [walk, Function.iterate_succ_apply']
      exact hf _
    have inj := F.distinct (fun i => (walk i).1) edge
    let path : Fin g ↪ T := ⟨fun i => walk i.val, fun _ _ h => inj (congrArg Prod.fst h)⟩
    have inB (i : Fin g) : B (start (path i)) := (f^[i.val] (⟨p, hp⟩ : U)).property
    refine ⟨⟨path.trans start, inB⟩, ?_⟩
    intro R hR thick
    let seen (a : A) (s : Fin (N+2)) := ∃ i : Fin d, R ((a, i), s)
    let red (a : A) := seen a 0
    have test (a : A) (s : Fin (N+2)) (hs : s.val ≤ N) (hr : seen a s) :
        seen a ⟨s.val + 1, by omega⟩ ∧ ∃ i, R (start (t a s.val i)) := by
      obtain ⟨i, hi⟩ := hr
      let u : V := ((a, i), s)
      let s' : Fin (N+2) := ⟨s.val + 1, by omega⟩
      have hu : out u = jump a s.val ∪ univ.map (forward a s') := by
        unfold out
        rw [dif_pos (show u.2.val ≤ N from hs)]
      constructor
      · obtain ⟨w, hw, hwR, hn⟩ := thick u hi (jump a s.val) (by simpa [jump] using hmk)
        rw [hu] at hw
        obtain ⟨j, _, rfl⟩ := mem_map.mp ((mem_union.mp hw).resolve_left hn)
        exact ⟨_, hwR⟩
      · obtain ⟨w, hw, hwR, hn⟩ := thick u hi (univ.map (forward a s'))
          (by simp only [card_map, card_univ, Fintype.card_fin]; omega)
        rw [hu] at hw
        obtain ⟨j, _, rfl⟩ := mem_map.mp ((mem_union.mp hw).resolve_right hn)
        exact ⟨j, hwR⟩
    have seed : ∃ a, red a := by
      obtain ⟨⟨⟨a,i⟩, s⟩, hi⟩ := hR
      by_cases h : s.val ≤ N
      · obtain ⟨j, hj⟩ := (test a s h ⟨i, hi⟩).2
        exact ⟨_, _, hj⟩
      · obtain ⟨w, hw, hr, _⟩ := thick ((a,i),s) hi ∅ (by simp; omega)
        dsimp [out] at hw
        rw [dif_neg h] at hw
        obtain ⟨j, _, rfl⟩ := mem_map.mp hw
        exact ⟨_, _, hr⟩
    have hit (a : A) (ha : red a) (q : Fin m ↪ T) (hq : ∀ i, F.E a (q i).1) :
        ∃ i, R (start (q i)) := by
      obtain ⟨s, hs, he⟩ := allTests a q hq
      have all (j : ℕ) (hj : j ≤ N) : seen a ⟨j, by omega⟩ := by
        induction j with
        | zero => exact ha
        | succ j ih => exact (test a ⟨j, by omega⟩ (by dsimp; omega) (ih (by omega))).1
      rw [← he]
      exact (test a ⟨s, by omega⟩ hs (all s hs)).2
    have every : ∀ a, red a := by
      apply F.spread red seed
      intro a b ha e
      let q : Fin m ↪ T := ⟨fun i => (b, Fin.castLE hmd i),
        fun _ _ h => Fin.ext (congrArg (fun z : T => z.2.val) h)⟩
      obtain ⟨i, hi⟩ := hit a ha q (fun _ => e)
      exact ⟨_, hi⟩
    obtain ⟨a, ha⟩ := F.cover (fun i => (path i).1)
    obtain ⟨i, hi⟩ := hit a (every a) ((Fin.castLEEmb hmg).trans path) (fun i => ha _)
    exact ⟨_, inB (Fin.castLE hmg i), hi⟩

private theorem construct (k g : ℕ) (hk : 3 ≤ k) (hg : 2 ≤ g) :
    ∃ (n : ℕ) (D : Fin n → Fin n → Prop) (_ : DecidableRel D),
      0 < n ∧ Loopless D ∧ (∃ c, IsCycle D g c) ∧
      (∀ v, outIn D v univ = k + min g (k-1) - 1) ∧
      ∀ B : Finset (Fin n), B.Nonempty → MinOutGE D B 1 → g ≤ #B ∧
        ∀ H : Finset (Fin n), H.Nonempty → MinOutGE D H k → ∃ v ∈ B, v ∈ H := by
  let : NeZero g := ⟨by omega⟩
  obtain ⟨A, instA, ⟨F⟩⟩ := frame hg
  obtain ⟨V, instV, out, c, hl, hd, hc, meets⟩ :=
    build (m := min g (k-1)) (k := k) (d := k + min g (k-1) - 1)
      F (by omega) (by omega) (by omega) (by omega)
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let D (i j : Fin n) := j ∈ (out (e.symm i)).map e.toEmbedding
  let : DecidableRel D := fun i j => by unfold D; infer_instance
  have arc (v w : V) : D (e v) (e w) ↔ w ∈ out v := by simp [D]
  refine ⟨n, D, inferInstance, (e (c 0)).pos, ?_, ⟨e ∘ c, hg, e.injective.comp c.injective, ?_⟩,
    ?_, ?_⟩
  · intro i
    obtain ⟨v, rfl⟩ := e.surjective i
    exact fun h => hl v ((arc v v).mp h)
  · intro i
    exact (arc _ _).mpr (hc i)
  · intro i
    have he : univ.filter (D i) = (out (e.symm i)).map e.toEmbedding := by
      ext j; simp only [mem_filter, mem_univ, true_and, D]
    rw [outIn, he, card_map, hd]
  · intro B hB hb
    have nonempty (S : Finset (Fin n)) (hS : S.Nonempty) : ∃ v, e v ∈ S := by
      obtain ⟨i, hi⟩ := hS
      exact ⟨e.symm i, by simpa⟩
    have next (v : V) (hv : e v ∈ B) : ∃ w ∈ out v, e w ∈ B := by
      obtain ⟨i, hi⟩ := card_pos.mp (show 0 < #(B.filter (D (e v))) from hb _ hv)
      obtain ⟨w, rfl⟩ := e.surjective i
      exact ⟨w, (arc _ _).mp (mem_filter.mp hi).2, (mem_filter.mp hi).1⟩
    obtain ⟨⟨p, hp⟩, hit⟩ := meets (fun v => e v ∈ B) (nonempty B hB) next
    constructor
    · have hs : univ.map (p.trans e.toEmbedding) ⊆ B := by
        intro i hi
        obtain ⟨j, _, rfl⟩ := mem_map.mp hi
        exact hp j
      simpa using card_le_card hs
    · intro H hH hh
      have thick : Thick out (fun v => e v ∈ H) k := by
        intro v hv s hs
        have lt : #(s.map e.toEmbedding) < #(H.filter (D (e v))) := by
          rw [card_map]; exact hs.trans_le (hh _ hv)
        obtain ⟨i, hi, hn⟩ := exists_mem_notMem_of_card_lt_card lt
        obtain ⟨w, rfl⟩ := e.surjective i
        exact ⟨w, (arc _ _).mp (mem_filter.mp hi).2, (mem_filter.mp hi).1,
          fun h => hn (mem_map_of_mem _ h)⟩
      obtain ⟨v, hv, hw⟩ := hit _ (nonempty H hH) thick
      exact ⟨_, hv, hw⟩

end
end SplitLower

open SplitLower

theorem solution (k g : ℕ) (hk : 3 ≤ k) (hg : 2 ≤ g) :
    ∃ (n : ℕ) (D : Fin n → Fin n → Prop) (_ : DecidableRel D),
      Loopless D ∧ Girth D g ∧ (∀ v, outIn D v univ = k + min g (k - 1) - 1) ∧
      ∀ (h : ℕ) (f : Fin h → Fin n) (H : Finset (Fin n)), IsCycle D h f → H.Nonempty →
        MinOutGE D H k → ∃ i, f i ∈ H := by
  obtain ⟨n, D, inst, _, hl, hc, hd, hit⟩ := construct k g hk hg
  have blue (h : ℕ) (f : Fin h → Fin n) (hf : IsCycle D h f) :
      (univ.image f).Nonempty ∧ MinOutGE D (univ.image f) 1 := by
    obtain ⟨hh, _, arcs⟩ := hf
    refine ⟨⟨_, mem_image_of_mem f (mem_univ ⟨0, by omega⟩)⟩, ?_⟩
    intro v hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), arcs i⟩⟩
  refine ⟨n, D, inst, hl, ⟨hc, ?_⟩, hd, ?_⟩
  · intro h hh f hf
    obtain ⟨ne, deg⟩ := blue h f hf
    have := (hit _ ne deg).1.trans card_image_le
    rw [card_univ, Fintype.card_fin] at this
    omega
  · intro h f H hf ne deg
    obtain ⟨bn, bd⟩ := blue h f hf
    obtain ⟨v, hv, hvH⟩ := (hit _ bn bd).2 H ne deg
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact ⟨i, hvH⟩
