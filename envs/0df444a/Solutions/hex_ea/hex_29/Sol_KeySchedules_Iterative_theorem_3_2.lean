-- Prove2me | solution 1 for KeySchedules.Iterative.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:39:41.850485+00:00
-- url     : https://prove2.me/submissions/87f5805f-3f8a-4a62-b670-1f626d59fe29

import Mathlib
import Definitions.hex_a1.hex_74.Def_KeySchedules_Iterative_Oracles
import Definitions.hex_07.hex_7e.Def_KeySchedules_Iterative_KeyedGames
import Definitions.hex_00.hex_bc.Def_KeySchedules_Iterative_Schedule

open KeySchedules.Iterative

/-- NF: distinct inputs and distinct outputs. -/
def ksNF {S : Type} (L : List (S × S)) : Prop := (L.map Prod.fst).Nodup ∧ (L.map Prod.snd).Nodup

def ksSat {S : Type} (L : List (S × S)) (ψ : Equiv.Perm S) : Prop := ∀ c ∈ L, ψ c.1 = c.2

lemma ksNF_append {S : Type} {L : List (S × S)} {c : S × S} (h : ksNF (L ++ [c])) :
    ksNF L ∧ c.1 ∉ L.map Prod.fst ∧ c.2 ∉ L.map Prod.snd := by
  obtain ⟨h1, h2⟩ := h
  simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append,
    List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self,
    List.mem_singleton, true_and] at h1 h2
  refine ⟨⟨h1.1, h2.1⟩, ?_, ?_⟩
  · intro hm; exact h1.2 _ hm _ rfl rfl
  · intro hm; exact h2.2 _ hm _ rfl rfl

lemma ks_step_keep {S : Type} [DecidableEq S] (L : List (S × S)) (ψ : Equiv.Perm S) (p q : S)
    (hpq : ψ p = q) (hp : p ∉ L.map Prod.fst) (hq : q ∉ L.map Prod.snd) :
    L.foldl exchangeStep ψ p = q := by
  induction L generalizing ψ with
  | nil => simpa using hpq
  | cons e L ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hp hq
    simp only [List.foldl_cons]
    apply ih _ _ hp.2 hq.2
    simp only [exchangeStep, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hp.1]
    · exact hpq
    · intro h; apply hq.1; rw [← hpq, h]; simp

lemma ks_fold_sat {S : Type} [DecidableEq S] (L : List (S × S)) (hL : ksNF L)
    (φ : Equiv.Perm S) : ksSat L (L.foldl exchangeStep φ) := by
  induction L generalizing φ with
  | nil => intro c hc; simp at hc
  | cons d L ih =>
    obtain ⟨h1, h2⟩ := hL
    simp only [List.map_cons, List.nodup_cons] at h1 h2
    intro c hc
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hc with rfl | hc
    · apply ks_step_keep _ _ _ _ _ h1.1 h2.1
      simp [exchangeStep]
    · exact ih ⟨h1.2, h2.2⟩ _ c hc

lemma ks_fold_prod {S : Type} [DecidableEq S] (L : List (S × S)) (φ : Equiv.Perm S) :
    ∃ l : List (S × S), l.length ≤ L.length ∧
      L.foldl exchangeStep φ = φ * (l.map (fun c => Equiv.swap c.1 c.2)).prod := by
  induction L generalizing φ with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons d L ih =>
    obtain ⟨l, hl, he⟩ := ih (exchangeStep φ d)
    refine ⟨(d.1, φ.symm d.2) :: l, by simp; omega, ?_⟩
    rw [List.foldl_cons, he]
    simp only [exchangeStep, List.map_cons, List.prod_cons, mul_assoc]

open Classical in
lemma ks_fold_count {S : Type} [Fintype S] [DecidableEq S] (L : List (S × S)) (hL : ksNF L)
    (ψ : Equiv.Perm S) (hψ : ksSat L ψ) :
    (Finset.univ.filter (fun φ : Equiv.Perm S => L.foldl exchangeStep φ = ψ)).card
      = (Fintype.card S).descFactorial L.length := by
  induction L using List.reverseRecOn generalizing ψ with
  | nil =>
    rw [List.length_nil, Nat.descFactorial_zero, Finset.card_eq_one]
    exact ⟨ψ, by ext φ; exact Finset.mem_filter.trans (by simp)⟩
  | append_singleton L c ih =>
    obtain ⟨hL', hc1, hc2⟩ := ksNF_append hL
    have hψL : ksSat L ψ := fun e he => hψ e (List.mem_append_left _ he)
    have hψc : ψ c.1 = c.2 := hψ c (by simp)
    let X : Finset S := Finset.univ.filter (fun x => x ∉ L.map Prod.fst)
    let g : S → Equiv.Perm S := fun x => ψ * Equiv.swap c.1 x
    have hg : Function.Injective g := by
      intro x y hxy
      have := congrArg (fun f => f (c.1)) (mul_left_cancel hxy)
      simpa using this
    -- T = image
    have hT : ∀ ψ' : Equiv.Perm S, (ksSat L ψ' ∧ exchangeStep ψ' c = ψ) ↔ ∃ x ∈ X, g x = ψ' := by
      intro ψ'
      constructor
      · rintro ⟨hs, he⟩
        refine ⟨ψ'.symm c.2, ?_, ?_⟩
        · simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hm
          obtain ⟨e, he', hex⟩ := List.mem_map.mp hm
          apply hc2
          have := hs e he'
          rw [hex] at this
          simp at this
          exact List.mem_map.mpr ⟨e, he', this.symm⟩
        · simp only [g, ← he, exchangeStep, mul_assoc, Equiv.swap_mul_self, mul_one]
      · rintro ⟨x, hx, rfl⟩
        simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hgx : g x x = c.2 := by simp [g, hψc]
        refine ⟨?_, ?_⟩
        · intro e he
          have h1 : e.1 ≠ c.1 := fun h => hc1 (h ▸ List.mem_map_of_mem he)
          have h2 : e.1 ≠ x := fun h => hx (h ▸ List.mem_map_of_mem he)
          simp only [g, Equiv.Perm.mul_apply]
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          exact hψL e he
        · have : (g x).symm c.2 = x := by rw [← hgx]; simp
          simp only [exchangeStep, this, g, mul_assoc, Equiv.swap_mul_self, mul_one]
    have hXcard : X.card = Fintype.card S - L.length := by
      have : X = (L.map Prod.fst).toFinsetᶜ := by ext; simp [X]
      rw [this, Finset.card_compl, List.toFinset_card_of_nodup hL'.1, List.length_map]
    -- decomposition
    have hdecomp : Finset.univ.filter (fun φ : Equiv.Perm S => (L ++ [c]).foldl exchangeStep φ = ψ)
        = X.biUnion (fun x => Finset.univ.filter (fun φ => L.foldl exchangeStep φ = g x)) := by
      ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      constructor
      · intro h
        obtain ⟨x, hx, hgx⟩ := (hT _).mp ⟨ks_fold_sat L hL' φ, h⟩
        exact ⟨x, hx, hgx.symm⟩
      · rintro ⟨x, hx, h⟩
        have := ((hT (g x)).mpr ⟨x, hx, rfl⟩).2
        rw [h]; exact this
    rw [hdecomp, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun x hx => ih hL' (g x) ((hT (g x)).mpr ⟨x, hx, rfl⟩).1)]
      rw [Finset.sum_const, hXcard, smul_eq_mul, List.length_append, List.length_singleton,
        Nat.descFactorial_succ]
    · intro x _ y _ hxy
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro φ h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hxy (hg (h1.2.symm.trans h2.2))

lemma ks_lip {S G : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (r : ℕ) (Out : S → G)
    (h : (Fin r → G) → ℝ) (h0 : ∀ k, 0 ≤ h k) (h1 : ∀ k, h k ≤ 1)
    (φ : Equiv.Perm S) (a x : S) :
    |avgX Out h (φ * Equiv.swap a x) - avgX Out h φ| ≤ 2 * (r : ℝ) / (Fintype.card S : ℝ) := by
  classical
  set σ := Equiv.swap a x
  let B : Finset S := (Finset.univ : Finset (Fin r × Bool)).image
    (fun p => (φ ^ p.1.val).symm (if p.2 then a else x))
  have hB : B.card ≤ 2 * r := by
    refine Finset.card_image_le.trans ?_
    simp [Finset.card_univ, mul_comm]
  have hgood : ∀ s ∉ B, KS Out r (φ * σ) s = KS Out r φ s := by
    intro s hs
    have hk : ∀ k, k ≤ r → ((φ * σ) ^ k) s = (φ ^ k) s := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih (by omega),
          Equiv.Perm.mul_apply]
        congr 1
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h; apply hs
          simp only [B, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨(⟨k, by omega⟩, true), by simp [← h]⟩
        · intro h; apply hs
          simp only [B, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨(⟨k, by omega⟩, false), by simp [← h]⟩
    funext i
    simp only [KS, statePath]
    rw [hk _ (by omega)]
  have hn : (0:ℝ) < Fintype.card S := by simp [Fintype.card_pos]
  unfold avgX
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hn)]
  rw [inv_mul_le_iff₀ hn]
  have hterm : ∀ s, |h (KS Out r (φ * σ) s) - h (KS Out r φ s)| ≤ if s ∈ B then 1 else 0 := by
    intro s
    split_ifs with hs
    · have := h0 (KS Out r (φ * σ) s); have := h1 (KS Out r (φ * σ) s)
      have := h0 (KS Out r φ s); have := h1 (KS Out r φ s)
      rw [abs_le]; constructor <;> linarith
    · rw [hgood s hs]; simp
  calc |∑ s, (h (KS Out r (φ * σ) s) - h (KS Out r φ s))|
      ≤ ∑ s, |h (KS Out r (φ * σ) s) - h (KS Out r φ s)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, (if s ∈ B then (1:ℝ) else 0) := Finset.sum_le_sum (fun s _ => hterm s)
    _ = B.card := by rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const]; simp
    _ ≤ 2 * r := by exact_mod_cast hB
    _ = Fintype.card S * (2 * r / Fintype.card S) := by field_simp

lemma ks_lip_list {S G : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (r : ℕ) (Out : S → G)
    (h : (Fin r → G) → ℝ) (h0 : ∀ k, 0 ≤ h k) (h1 : ∀ k, h k ≤ 1)
    (l : List (S × S)) (φ : Equiv.Perm S) :
    |avgX Out h (φ * (l.map (fun c => Equiv.swap c.1 c.2)).prod) - avgX Out h φ|
      ≤ l.length * (2 * (r : ℝ) / (Fintype.card S : ℝ)) := by
  induction l generalizing φ with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ← mul_assoc]
    have h1' := ih (φ * Equiv.swap c.1 c.2)
    have h2' := ks_lip r Out h h0 h1 φ c.1 c.2
    have := abs_sub_le (avgX Out h (φ * Equiv.swap c.1 c.2 *
      (l.map (fun c => Equiv.swap c.1 c.2)).prod)) (avgX Out h (φ * Equiv.swap c.1 c.2))
      (avgX Out h φ)
    push_cast
    linarith

lemma ks_path_of {S : Type} (r : ℕ) (s : S) (z : Fin r → S) (φ : Equiv.Perm S)
    (hφ : ∀ i, φ (pathInputs s z i) = z i) : statePath φ r s = z := by
  funext i
  obtain ⟨k, hk⟩ := i
  simp only [statePath]
  induction k with
  | zero =>
    have := hφ ⟨0, hk⟩
    simpa [pathInputs] using this
  | succ k ih =>
    have h1 := ih (by omega)
    have := hφ ⟨k+1, hk⟩
    simp only [pathInputs] at this
    rw [pow_succ', Equiv.Perm.mul_apply, h1]
    simpa using this

lemma ks_inputs_of_path {S : Type} (r : ℕ) (s : S) (z : Fin r → S) (φ : Equiv.Perm S)
    (hp : statePath φ r s = z) (i : Fin r) : φ (pathInputs s z i) = z i := by
  subst hp
  obtain ⟨k, hk⟩ := i
  simp only [pathInputs, statePath]
  split_ifs with h0
  · subst h0; simp
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [pow_succ' φ (j+1)]; rfl

lemma ks_mem_constraints {S : Type} [DecidableEq S] (r : ℕ) (s : S) (z : Fin r → S)
    (c : S × S) : c ∈ constraints s z ↔ ∃ i, (pathInputs s z i, z i) = c := by
  simp [constraints, List.mem_dedup]

theorem ks_step2 {S G : Type} [AddCommGroup G] [Fintype G] [Fintype S] [DecidableEq S]
    [Nonempty S] (r : ℕ) (hr : 1 ≤ r) (Out : S → G) (hOut : IsBalanced Out)
    (h : (Fin r → G) → ℝ) (h0 : ∀ k, 0 ≤ h k) (h1 : ∀ k, h k ≤ 1)
    (s : S) (z : Fin r → S) (hpos : ∃ φ : Equiv.Perm S, statePath φ r s = z) :
    (∀ φ : Equiv.Perm S, statePath φ r s = z ↔ ∀ c ∈ constraints s z, φ c.1 = c.2) ∧
    (constraints s z).length ≤ r ∧
    ((constraints s z).map Prod.fst).Nodup ∧
    ((constraints s z).map Prod.snd).Nodup ∧
    (∀ φ : Equiv.Perm S, statePath (exchange s z φ) r s = z) ∧
    (∀ ψ : Equiv.Perm S, statePath ψ r s = z →
      ({φ : Equiv.Perm S | exchange s z φ = ψ}.ncard : ℝ) / (Fintype.card (Equiv.Perm S) : ℝ)
        = 1 / ({φ : Equiv.Perm S | statePath φ r s = z}.ncard : ℝ)) ∧
    (∀ φ : Equiv.Perm S, ∃ l : List (S × S), l.length ≤ (constraints s z).length ∧
      exchange s z φ = φ * (l.map (fun c => Equiv.swap c.1 c.2)).prod) ∧
    (∀ (φ : Equiv.Perm S) (a x : S),
      |avgX Out h (φ * Equiv.swap a x) - avgX Out h φ| ≤ 2 * (r : ℝ) / (Fintype.card S : ℝ)) ∧
    (∀ φ : Equiv.Perm S,
      |avgX Out h (exchange s z φ) - avgX Out h φ|
        ≤ 2 * (r : ℝ) ^ 2 / (Fintype.card S : ℝ)) := by
  classical
  set L := constraints s z with hLdef
  have hiff : ∀ φ : Equiv.Perm S, statePath φ r s = z ↔ ∀ c ∈ L, φ c.1 = c.2 := by
    intro φ
    constructor
    · intro hp c hc
      obtain ⟨i, rfl⟩ := (ks_mem_constraints r s z c).mp hc
      exact ks_inputs_of_path r s z φ hp i
    · intro hc
      apply ks_path_of
      intro i
      exact hc _ ((ks_mem_constraints r s z _).mpr ⟨i, rfl⟩)
  have hlen : L.length ≤ r := by
    have := (List.dedup_sublist ((List.finRange r).map
      (fun i => (pathInputs s z i, z i)))).length_le
    simpa [L, constraints] using this
  obtain ⟨φs, hφs⟩ := hpos
  have hsat := (hiff φs).mp hφs
  have hnd : L.Nodup := List.nodup_dedup _
  have hfst : (L.map Prod.fst).Nodup := by
    refine List.Nodup.map_on (fun c hc d hd he => ?_) hnd
    have h1 := hsat c hc; have h2 := hsat d hd
    exact Prod.ext he (by rw [← h1, ← h2, he])
  have hsnd : (L.map Prod.snd).Nodup := by
    refine List.Nodup.map_on (fun c hc d hd he => ?_) hnd
    have h1 := hsat c hc; have h2 := hsat d hd
    have : c.1 = d.1 := φs.injective (by rw [h1, h2, he])
    exact Prod.ext this he
  have hNF : ksNF L := ⟨hfst, hsnd⟩
  have hex : ∀ φ, statePath (exchange s z φ) r s = z := by
    intro φ
    exact (hiff _).mpr (ks_fold_sat L hNF φ)
  have hlip := ks_lip r Out h h0 h1
  refine ⟨hiff, hlen, hfst, hsnd, hex, ?_, fun φ => ks_fold_prod L φ, hlip, ?_⟩
  · intro ψ hψ
    have hcount : ({φ : Equiv.Perm S | exchange s z φ = ψ}.ncard : ℝ)
        = (Fintype.card S).descFactorial L.length := by
      have e1 : {φ : Equiv.Perm S | exchange s z φ = ψ}
          = ↑(Finset.univ.filter (fun φ : Equiv.Perm S => L.foldl exchangeStep φ = ψ)) := by
        ext; simp [exchange, L]
      rw [e1, Set.ncard_coe_finset]
      exact_mod_cast ks_fold_count L hNF ψ ((hiff ψ).mp hψ)
    set E := Finset.univ.filter (fun φ : Equiv.Perm S => statePath φ r s = z)
    have hE : ({φ : Equiv.Perm S | statePath φ r s = z}.ncard : ℝ) = E.card := by
      rw [← Set.ncard_coe_finset E]; congr 2; ext; simp [E]
    have htot : Fintype.card (Equiv.Perm S) = E.card * (Fintype.card S).descFactorial L.length := by
      have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm S)))
        (t := E) (f := fun φ => L.foldl exchangeStep φ) (by
          intro φ _
          have := hex φ
          simp only [E, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
          exact this)
      rw [Finset.card_univ] at this
      rw [this]
      rw [Finset.sum_congr rfl (g := fun _ => (Fintype.card S).descFactorial L.length)]
      · rw [Finset.sum_const, smul_eq_mul]
      · intro ψ' hψ'
        have hψ'' : statePath ψ' r s = z := by simpa [E] using hψ'
        exact ks_fold_count L hNF ψ' ((hiff ψ').mp hψ'')
    have hEpos : (0:ℝ) < E.card := by
      have : φs ∈ E := by simp [E, hφs]
      exact_mod_cast Finset.card_pos.mpr ⟨φs, this⟩
    rw [hcount, hE, htot]
    push_cast
    have hd : (0:ℝ) < (Fintype.card S).descFactorial L.length := by
      have : 0 < Fintype.card (Equiv.Perm S) := Fintype.card_pos
      rw [htot] at this
      exact_mod_cast Nat.pos_of_mul_pos_left this
    field_simp
  · intro φ
    obtain ⟨l, hl, he⟩ := ks_fold_prod L φ
    have := ks_lip_list r Out h h0 h1 l φ
    have hfold : exchange s z φ = L.foldl exchangeStep φ := rfl
    rw [hfold, he]
    refine this.trans ?_
    have hn : (0:ℝ) < Fintype.card S := by simp [Fintype.card_pos]
    have hl' : (l.length : ℝ) ≤ r := by exact_mod_cast hl.trans hlen
    have : (0:ℝ) ≤ 2 * r / Fintype.card S := by positivity
    calc (l.length : ℝ) * (2 * r / Fintype.card S) ≤ r * (2 * r / Fintype.card S) :=
          mul_le_mul_of_nonneg_right hl' this
      _ = 2 * (r : ℝ) ^ 2 / Fintype.card S := by ring

theorem ks_cond {S G : Type} [AddCommGroup G] [Fintype G] [Fintype S]
    [DecidableEq S] [Nonempty S] (r : ℕ) (hr : 1 ≤ r) (Out : S → G) (hOut : IsBalanced Out)
    (h : (Fin r → G) → ℝ) (h0 : ∀ k, 0 ≤ h k) (h1 : ∀ k, h k ≤ 1)
    (s : S) (z : Fin r → S) (hpos : ∃ φ : Equiv.Perm S, statePath φ r s = z)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    condMgf Out h s z θ
      ≤ Real.exp (2 * (r : ℝ) ^ 2 * θ / (Fintype.card S : ℝ)) * mgfF Out h θ := by
  classical
  obtain ⟨_, _, _, _, hex, hunif, _, _, hlip⟩ := ks_step2 r hr Out hOut h h0 h1 s z hpos
  set N : ℝ := (Fintype.card (Equiv.Perm S) : ℝ)
  have hN : 0 < N := by simp [N, Fintype.card_pos]
  set E := Finset.univ.filter (fun φ : Equiv.Perm S => statePath φ r s = z)
  have hEset : {φ : Equiv.Perm S | statePath φ r s = z} = ↑E := by ext; simp [E]
  have hEpos : (0:ℝ) < E.card := by
    obtain ⟨φs, hφs⟩ := hpos
    exact_mod_cast Finset.card_pos.mpr ⟨φs, by simp [E, hφs]⟩
  set f : Equiv.Perm S → ℝ := fun φ => Real.exp (θ * avgX Out h φ)
  have hcnt : ∀ ψ ∈ E, ((Finset.univ.filter (fun φ => exchange s z φ = ψ)).card : ℝ)
      = N / E.card := by
    intro ψ hψ
    have hψ' : statePath ψ r s = z := by simpa [E] using hψ
    have := hunif ψ hψ'
    rw [hEset, Set.ncard_coe_finset] at this
    have e1 : {φ : Equiv.Perm S | exchange s z φ = ψ}
        = ↑(Finset.univ.filter (fun φ : Equiv.Perm S => exchange s z φ = ψ)) := by
      ext; simp
    rw [e1, Set.ncard_coe_finset] at this
    rw [div_eq_div_iff hN.ne' hEpos.ne'] at this
    field_simp
    linarith
  have hsum : ∑ φ, f (exchange s z φ) = N / E.card * ∑ ψ ∈ E, f ψ := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := E)
      (g := fun φ => exchange s z φ) (by intro φ _; simp [E, hex φ])]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ψ hψ => ?_)
    rw [Finset.sum_congr rfl (g := fun _ => f ψ)]
    · rw [Finset.sum_const, nsmul_eq_mul, hcnt ψ hψ]
    · intro φ hφ; simp only [Finset.mem_filter] at hφ; rw [hφ.2]
  have hcond : condMgf Out h s z θ = N⁻¹ * ∑ φ, f (exchange s z φ) := by
    unfold condMgf
    rw [hEset, finsum_mem_coe_finset, Set.ncard_coe_finset, hsum]
    field_simp
    rfl
  rw [hcond, mgfF, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum (fun φ _ => ?_)
  rw [← mul_assoc, mul_comm _ N⁻¹, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN.le)
  simp only [f]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := hlip φ
  have hle : avgX Out h (exchange s z φ) ≤ avgX Out h φ + 2 * (r:ℝ) ^ 2 / Fintype.card S := by
    have := (abs_le.mp this).2; linarith
  have := mul_le_mul_of_nonneg_left hle hθ
  have e : θ * (2 * (r:ℝ) ^ 2 / Fintype.card S) = 2 * (r:ℝ) ^ 2 * θ / Fintype.card S := by ring
  linarith

lemma ks_F_deriv {S G : Type} [Fintype S] [DecidableEq S] {r : ℕ} (Out : S → G)
    (h : (Fin r → G) → ℝ) (t : ℝ) :
    HasDerivAt (mgfF Out h)
      ((Fintype.card (Equiv.Perm S) : ℝ)⁻¹ *
        ∑ φ : Equiv.Perm S, avgX Out h φ * Real.exp (t * avgX Out h φ)) t := by
  have : mgfF Out h = fun θ => (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ *
      ∑ φ : Equiv.Perm S, Real.exp (θ * avgX Out h φ) := rfl
  rw [this]
  apply HasDerivAt.const_mul
  have := HasDerivAt.fun_sum (u := Finset.univ) (x := t)
    (A := fun φ θ => Real.exp (θ * avgX Out h φ))
    (A' := fun φ => avgX Out h φ * Real.exp (t * avgX Out h φ)) (by
      intro φ _
      have := ((hasDerivAt_id t).mul_const (avgX Out h φ)).exp
      simpa [mul_comm] using this)
  exact this

lemma ks_F_pos {S G : Type} [Fintype S] [DecidableEq S] {r : ℕ} (Out : S → G)
    (h : (Fin r → G) → ℝ) (t : ℝ) : 0 < mgfF Out h t := by
  unfold mgfF
  apply mul_pos
  · simp [Fintype.card_pos]
  · exact Finset.sum_pos (fun φ _ => Real.exp_pos _) Finset.univ_nonempty

lemma ks_finsum_R {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} (s : S) (F : (Fin r → S) → ℝ) :
    ∑ᶠ z ∈ {z : Fin r → S | ∃ φ : Equiv.Perm S, statePath φ r s = z}, F z
      = ∑ z ∈ Finset.univ.filter (fun z : Fin r → S => ∃ φ : Equiv.Perm S, statePath φ r s = z),
          F z := by
  rw [← finsum_mem_coe_finset]; congr 1; ext z; simp

lemma ks_ident {S G : Type} [Fintype S] [DecidableEq S] [Nonempty S] {r : ℕ} (Out : S → G)
    (h : (Fin r → G) → ℝ) (g : Equiv.Perm S → ℝ) :
    (Fintype.card S : ℝ)⁻¹ * ∑ s : S,
          ∑ᶠ z ∈ {z : Fin r → S | ∃ φ : Equiv.Perm S, statePath φ r s = z},
            htilde Out h z *
              (({φ : Equiv.Perm S | statePath φ r s = z}.ncard : ℝ) /
                (Fintype.card (Equiv.Perm S) : ℝ)) *
              ((∑ᶠ φ ∈ {φ : Equiv.Perm S | statePath φ r s = z}, g φ) /
                ({φ : Equiv.Perm S | statePath φ r s = z}.ncard : ℝ))
      = (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ * ∑ φ : Equiv.Perm S, avgX Out h φ * g φ := by
  classical
  have hN : (0:ℝ) < (Fintype.card (Equiv.Perm S) : ℝ) := by simp [Fintype.card_pos]
  have hs : ∀ s : S,
      ∑ᶠ z ∈ {z : Fin r → S | ∃ φ : Equiv.Perm S, statePath φ r s = z},
            htilde Out h z *
              (({φ : Equiv.Perm S | statePath φ r s = z}.ncard : ℝ) /
                (Fintype.card (Equiv.Perm S) : ℝ)) *
              ((∑ᶠ φ ∈ {φ : Equiv.Perm S | statePath φ r s = z}, g φ) /
                ({φ : Equiv.Perm S | statePath φ r s = z}.ncard : ℝ))
        = (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ * ∑ φ : Equiv.Perm S, h (KS Out r φ s) * g φ := by
    intro s
    set R := Finset.univ.filter (fun z : Fin r → S => ∃ φ : Equiv.Perm S, statePath φ r s = z)
    rw [ks_finsum_R]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := R)
      (g := fun φ => statePath φ r s) (by intro φ _; simp [R]), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    set E := Finset.univ.filter (fun φ : Equiv.Perm S => statePath φ r s = z)
    have hE : {φ : Equiv.Perm S | statePath φ r s = z} = ↑E := by ext; simp [E]
    have hEpos : (0:ℝ) < E.card := by
      obtain ⟨φs, hφs⟩ : ∃ φ : Equiv.Perm S, statePath φ r s = z := by simpa [R] using hz
      exact_mod_cast Finset.card_pos.mpr ⟨φs, by simp [E, hφs]⟩
    rw [hE, finsum_mem_coe_finset, Set.ncard_coe_finset]
    have : ∑ φ ∈ E, h (KS Out r φ s) * g φ = htilde Out h z * ∑ φ ∈ E, g φ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun φ hφ => ?_)
      simp only [E, Finset.mem_filter] at hφ
      rw [← hφ.2]; rfl
    rw [this]
    field_simp
  simp_rw [hs]
  unfold avgX
  rw [Finset.mul_sum, Finset.mul_sum]
  simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun φ _ => Finset.sum_congr rfl (fun s _ => ?_))
  ring

theorem ks_logF {S G : Type} [AddCommGroup G] [Fintype G] [Fintype S]
    [DecidableEq S] [Nonempty S] (r : ℕ) (hr : 1 ≤ r) (Out : S → G) (hOut : IsBalanced Out)
    (h : (Fin r → G) → ℝ) (h0 : ∀ k, 0 ≤ h k) (h1 : ∀ k, h k ≤ 1)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    HasDerivAt (mgfF Out h)
      ((Fintype.card (Equiv.Perm S) : ℝ)⁻¹ *
        ∑ φ : Equiv.Perm S, avgX Out h φ * Real.exp (θ * avgX Out h φ)) θ ∧
    (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ *
        ∑ φ : Equiv.Perm S, avgX Out h φ * Real.exp (θ * avgX Out h φ)
      = (Fintype.card S : ℝ)⁻¹ * ∑ s : S,
          ∑ᶠ z ∈ {z : Fin r → S | ∃ φ : Equiv.Perm S, statePath φ r s = z},
            htilde Out h z *
              (({φ : Equiv.Perm S | statePath φ r s = z}.ncard : ℝ) /
                (Fintype.card (Equiv.Perm S) : ℝ)) * condMgf Out h s z θ ∧
    (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ *
        ∑ φ : Equiv.Perm S, avgX Out h φ * Real.exp (θ * avgX Out h φ)
      ≤ meanMu Out h * Real.exp (2 * (r : ℝ) ^ 2 * θ / (Fintype.card S : ℝ)) * mgfF Out h θ ∧
    Real.log (mgfF Out h θ)
      ≤ meanMu Out h * (Fintype.card S : ℝ) / (2 * (r : ℝ) ^ 2) *
          (Real.exp (2 * (r : ℝ) ^ 2 * θ / (Fintype.card S : ℝ)) - 1) := by
  classical
  have hn : (0:ℝ) < (Fintype.card S : ℝ) := by simp [Fintype.card_pos]
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hb : ∀ t : ℝ, (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ *
        ∑ φ : Equiv.Perm S, avgX Out h φ * Real.exp (t * avgX Out h φ)
      = (Fintype.card S : ℝ)⁻¹ * ∑ s : S,
          ∑ᶠ z ∈ {z : Fin r → S | ∃ φ : Equiv.Perm S, statePath φ r s = z},
            htilde Out h z *
              (({φ : Equiv.Perm S | statePath φ r s = z}.ncard : ℝ) /
                (Fintype.card (Equiv.Perm S) : ℝ)) * condMgf Out h s z t := by
    intro t
    rw [← ks_ident Out h (fun φ => Real.exp (t * avgX Out h φ))]
    rfl
  have hcb : ∀ t : ℝ, 0 ≤ t → (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ *
        ∑ φ : Equiv.Perm S, avgX Out h φ * Real.exp (t * avgX Out h φ)
      ≤ meanMu Out h * Real.exp (2 * (r : ℝ) ^ 2 * t / (Fintype.card S : ℝ)) * mgfF Out h t := by
    intro t ht
    set K := Real.exp (2 * (r : ℝ) ^ 2 * t / (Fintype.card S : ℝ)) * mgfF Out h t with hKdef
    have hK := ks_ident Out h (fun _ => K)
    have hμ : (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ * ∑ φ : Equiv.Perm S, avgX Out h φ * K
        = meanMu Out h * K := by
      simp only [meanMu, ← Finset.sum_mul]; ring
    rw [hμ] at hK
    rw [mul_assoc, ← hK, hb t]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn.le)
    refine Finset.sum_le_sum (fun s _ => ?_)
    rw [ks_finsum_R, ks_finsum_R]
    refine Finset.sum_le_sum (fun z hz => ?_)
    have hpos : ∃ φ : Equiv.Perm S, statePath φ r s = z := by simpa using hz
    set E := Finset.univ.filter (fun φ : Equiv.Perm S => statePath φ r s = z)
    have hE : {φ : Equiv.Perm S | statePath φ r s = z} = ↑E := by ext; simp [E]
    have hEpos : (0:ℝ) < E.card := by
      obtain ⟨φs, hφs⟩ := hpos
      exact_mod_cast Finset.card_pos.mpr ⟨φs, by simp [E, hφs]⟩
    have hconst : (∑ᶠ φ ∈ {φ : Equiv.Perm S | statePath φ r s = z}, (fun _ => K) φ) /
        ({φ : Equiv.Perm S | statePath φ r s = z}.ncard : ℝ) = K := by
      rw [hE, finsum_mem_coe_finset, Set.ncard_coe_finset, Finset.sum_const, nsmul_eq_mul]
      field_simp
    rw [hconst]
    have hcm := ks_cond r hr Out hOut h h0 h1 s z hpos t ht
    have hh : 0 ≤ htilde Out h z := h0 _
    have hp : (0:ℝ) ≤ ({φ : Equiv.Perm S | statePath φ r s = z}.ncard : ℝ) /
        (Fintype.card (Equiv.Perm S) : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left hcm (mul_nonneg hh hp)
  refine ⟨ks_F_deriv Out h θ, hb θ, hcb θ hθ, ?_⟩
  -- (d)
  set μ := meanMu Out h
  set a : ℝ := 2 * (r : ℝ) ^ 2 / (Fintype.card S : ℝ)
  have ha : 0 < a := by positivity
  let Gf : ℝ → ℝ := fun t => Real.log (mgfF Out h t)
      - μ * (Fintype.card S : ℝ) / (2 * (r : ℝ) ^ 2) *
          (Real.exp (2 * (r : ℝ) ^ 2 * t / (Fintype.card S : ℝ)) - 1)
  let Gd : ℝ → ℝ := fun t => ((Fintype.card (Equiv.Perm S) : ℝ)⁻¹ *
        ∑ φ : Equiv.Perm S, avgX Out h φ * Real.exp (t * avgX Out h φ)) / mgfF Out h t
      - μ * (Fintype.card S : ℝ) / (2 * (r : ℝ) ^ 2) *
          (Real.exp (2 * (r : ℝ) ^ 2 * t / (Fintype.card S : ℝ)) * a)
  have hGd : ∀ t, HasDerivAt Gf (Gd t) t := by
    intro t
    have hlin : HasDerivAt (fun t => 2 * (r : ℝ) ^ 2 * t / (Fintype.card S : ℝ)) a t := by
      simpa [a] using ((hasDerivAt_id t).const_mul (2 * (r : ℝ) ^ 2)).div_const
        (Fintype.card S : ℝ)
    have := ((ks_F_deriv Out h t).log (ks_F_pos Out h t).ne').sub
      ((hlin.exp.sub_const 1).const_mul (μ * (Fintype.card S : ℝ) / (2 * (r : ℝ) ^ 2)))
    exact this
  have hanti : AntitoneOn Gf (Set.Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t _ => (hGd t).continuousAt.continuousWithinAt)
      (fun t _ => (hGd t).hasDerivWithinAt)
    intro t ht
    rw [interior_Ici] at ht
    have ht' : 0 ≤ t := le_of_lt ht
    have hc := hcb t ht'
    have hF := ks_F_pos Out h t
    simp only [Gd]
    have e1 : μ * (Fintype.card S : ℝ) / (2 * (r : ℝ) ^ 2) *
        (Real.exp (2 * (r : ℝ) ^ 2 * t / (Fintype.card S : ℝ)) * a)
        = μ * Real.exp (2 * (r : ℝ) ^ 2 * t / (Fintype.card S : ℝ)) := by
      simp only [a]; field_simp
    rw [e1, sub_nonpos, div_le_iff₀ hF]
    exact hc
  have hG0 : Gf 0 = 0 := by
    simp only [Gf, mgfF, zero_mul, Real.exp_zero, mul_zero, zero_div, sub_self,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [inv_mul_cancel₀ (by simp [Fintype.card_pos]), Real.log_one]
    norm_num
  have := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hθ) hθ
  rw [hG0] at this
  simp only [Gf] at this
  linarith

lemma ks_card_fiber {S G : Type} [Fintype G] [Fintype S] [DecidableEq S]
    (r : ℕ) (j : Fin r) (F : (Fin r → S) → S)
    (hF : ∀ z x, F (Function.update z j x) = F z) :
    (Finset.univ.filter (fun z : Fin r → S => z j = F z)).card * Fintype.card S
      = Fintype.card S ^ r := by
  have e : {z : Fin r → S // z j = F z} × S ≃ (Fin r → S) :=
    { toFun := fun p => Function.update p.1.1 j p.2
      invFun := fun y => (⟨Function.update y j (F y), by simp [hF]⟩, y j)
      left_inv := by
        rintro ⟨⟨z, hz⟩, x⟩
        simp only [Function.update_self, Prod.mk.injEq, Subtype.mk.injEq, and_true]
        rw [hF, Function.update_idem, ← hz, Function.update_eq_self]
      right_inv := by
        intro y
        simp }
  have := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_subtype] at this
  simpa [Fintype.card_fun] using this

open Classical in
lemma ks_nongood {S : Type} [Fintype S] [DecidableEq S] (r : ℕ) (s : S) :
    (Finset.univ.filter (fun z : Fin r → S => ¬ IsGood s z)).card * Fintype.card S
      ≤ r * (r - 1) * Fintype.card S ^ r := by
  classical
  set n := Fintype.card S
  let A : Fin r → Fin r → Finset (Fin r → S) := fun i j =>
    Finset.univ.filter (fun z : Fin r → S => z j = z i)
  let C : Fin r → Finset (Fin r → S) := fun k =>
    Finset.univ.filter (fun z : Fin r → S => z k = (fun _ => s) z)
  let K : Finset (Fin r) := Finset.univ.filter (fun k : Fin r => k.val + 1 < r)
  have hsub : Finset.univ.filter (fun z : Fin r → S => ¬ IsGood s z) ⊆
      (Finset.univ.biUnion fun j => (Finset.Iio j).biUnion fun i => A i j) ∪ K.biUnion C := by
    intro z hz
    replace hz : ¬ (Function.Injective (pathInputs s z) ∧ Function.Injective z) := by
      simpa [IsGood] using hz
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Iio,
      A, C, K, Finset.mem_filter]
    by_cases hzi : Function.Injective z
    · have ha : ¬ Function.Injective (pathInputs s z) := fun h => hz ⟨h, hzi⟩
      simp only [Function.Injective, not_forall] at ha
      obtain ⟨i, j, hij, hne⟩ := ha
      have key : ∀ i j : Fin r, i < j → pathInputs s z i = pathInputs s z j →
          (∃ j : Fin r, ∃ i, i < j ∧ z j = z i) ∨ (∃ k : Fin r, k.val + 1 < r ∧ z k = s) := by
        intro i j hlt heq
        simp only [pathInputs] at heq
        have hj : j.val ≠ 0 := by
          have : (i:ℕ) < j := hlt
          omega
        rw [dif_neg hj] at heq
        by_cases hi : i.val = 0
        · rw [dif_pos hi] at heq
          right
          exact ⟨⟨j.val - 1, by omega⟩, by simp; omega, heq.symm⟩
        · rw [dif_neg hi] at heq
          left
          refine ⟨⟨j.val - 1, by omega⟩, ⟨i.val - 1, by omega⟩, ?_, heq.symm⟩
          show i.val - 1 < j.val - 1
          have : (i:ℕ) < j := hlt
          omega
      rcases lt_or_gt_of_ne hne with h | h
      · exact key i j h hij
      · exact key j i h hij.symm
    · simp only [Function.Injective, not_forall] at hzi
      obtain ⟨i, j, hij, hne⟩ := hzi
      left
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨j, i, h, hij.symm⟩
      · exact ⟨i, j, h, hij⟩
  have hA : ∀ i j : Fin r, i < j → (A i j).card * n = n ^ r := by
    intro i j hlt
    exact ks_card_fiber (G := S) r j (fun z => z i)
      (fun z x => by simp [Function.update_of_ne (ne_of_lt hlt)])
  have hC : ∀ k : Fin r, (C k).card * n = n ^ r := by
    intro k
    exact ks_card_fiber (G := S) r k (fun _ => s) (fun z x => rfl)
  have hK : K.card ≤ r - 1 := by
    have : K.card ≤ (Finset.range (r - 1)).card := by
      apply Finset.card_le_card_of_injOn (fun k => k.val)
      · intro k hk
        simp only [K, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hk
        simp; omega
      · intro x _ y _ hxy; exact Fin.ext hxy
    simpa using this
  have hsumj : (∑ j : Fin r, (j : ℕ)) * 2 = r * (r - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) r, Finset.sum_range_id_mul_two]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
    (Finset.univ.biUnion fun j => (Finset.Iio j).biUnion fun i => A i j) (K.biUnion C)
  have h3 : (Finset.univ.biUnion fun j => (Finset.Iio j).biUnion fun i => A i j).card * n
      ≤ (∑ j : Fin r, (j : ℕ)) * n ^ r := by
    refine (Nat.mul_le_mul_right n Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum (fun j _ => ?_)
    refine (Nat.mul_le_mul_right n Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun i hi => hA i j (Finset.mem_Iio.mp hi))]
    simp [Fin.card_Iio]
  have h4 : (K.biUnion C).card * n ≤ (r - 1) * n ^ r := by
    refine (Nat.mul_le_mul_right n Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul, Finset.sum_congr rfl (fun k _ => hC k), Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hK
  have h5 : (∑ j : Fin r, (j : ℕ)) + (r - 1) ≤ r * (r - 1) := by
    rcases Nat.lt_or_ge r 2 with hr | hr
    · interval_cases r <;> simp_all
    · have : 2 * (r - 1) ≤ r * (r - 1) := Nat.mul_le_mul_right _ hr
      omega
  calc (Finset.univ.filter (fun z : Fin r → S => ¬ IsGood s z)).card * n
      ≤ ((Finset.univ.biUnion fun j => (Finset.Iio j).biUnion fun i => A i j).card
          + (K.biUnion C).card) * n := Nat.mul_le_mul_right n (h1.trans h2)
    _ ≤ (∑ j : Fin r, (j : ℕ)) * n ^ r + (r - 1) * n ^ r := by rw [add_mul]; omega
    _ ≤ r * (r - 1) * n ^ r := by rw [← add_mul]; exact Nat.mul_le_mul_right _ h5
lemma ks_sum_htilde {S G : Type} [AddCommGroup G] [Fintype G] [Fintype S] [DecidableEq S]
    (r : ℕ) (Out : S → G) (hOut : IsBalanced Out) (h : (Fin r → G) → ℝ) :
    ∑ z : Fin r → S, htilde Out h z = (Fintype.card S : ℝ) ^ r * alphaMean h := by
  classical
  set m : ℕ := (Out ⁻¹' {(0:G)}).ncard
  have hfib : ∀ k : G, (Finset.univ.filter (fun x : S => Out x = k)).card = m := by
    intro k
    have h1 := hOut k
    have h2 := hOut 0
    have hG : 0 < Fintype.card G := Fintype.card_pos
    have : (Out ⁻¹' {k}).ncard = m := by
      have := h1.trans h2.symm
      exact Nat.eq_of_mul_eq_mul_right hG this
    rw [← this, ← Set.ncard_coe_finset]
    congr 1; ext x; simp
  have hcnt : ∀ k : Fin r → G,
      (Finset.univ.filter (fun z : Fin r → S => (fun i => Out (z i)) = k)).card = m ^ r := by
    intro k
    have : Finset.univ.filter (fun z : Fin r → S => (fun i => Out (z i)) = k)
        = Fintype.piFinset (fun i => Finset.univ.filter (fun x : S => Out x = k i)) := by
      ext z; simp [Fintype.mem_piFinset, funext_iff]
    rw [this, Fintype.card_piFinset]
    simp [hfib]
  have hsum : ∑ z : Fin r → S, htilde Out h z = (m : ℝ) ^ r * ∑ k, h k := by
    rw [← Finset.sum_fiberwise Finset.univ (fun z : Fin r → S => (fun i => Out (z i)))
      (fun z => htilde Out h z), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_congr rfl (g := fun _ => h k)]
    · rw [Finset.sum_const, hcnt, nsmul_eq_mul]; push_cast; ring
    · intro z hz
      simp only [Finset.mem_filter] at hz
      simp [htilde, hz.2]
  rw [hsum, alphaMean]
  have hbal : (m : ℝ) * Fintype.card G = Fintype.card S := by exact_mod_cast hOut 0
  have hG : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [Fintype.card_fun, Fintype.card_fin, ← hbal]
  push_cast
  rw [mul_pow]
  field_simp
lemma ks_good_count {S : Type} [Fintype S] [DecidableEq S] (r : ℕ) (s : S) (z : Fin r → S)
    (hg : IsGood s z) :
    Fintype.card (Equiv.Perm S) ≤
      (Finset.univ.filter (fun φ : Equiv.Perm S => statePath φ r s = z)).card
        * Fintype.card S ^ r := by
  classical
  obtain ⟨ha, hz⟩ := hg
  set a := pathInputs s z
  have hr : r ≤ Fintype.card S := by
    simpa using Fintype.card_le_of_injective z hz
  let e : {x // x ∈ Set.range a} ≃ {x // x ∈ Set.range z} :=
    (Equiv.ofInjective a ha).symm.trans (Equiv.ofInjective z hz)
  let φ0 : Equiv.Perm S := e.extendSubtype
  have hφ0 : ∀ i, φ0 (a i) = z i := by
    intro i
    simp only [φ0]
    rw [Equiv.extendSubtype_apply_of_mem e (a i) ⟨i, rfl⟩]
    simp only [e, Equiv.trans_apply]
    rw [Equiv.ofInjective_symm_apply]
    rfl
  let T : Finset S := Finset.univ.image a
  have hT : T.card = r := by
    rw [Finset.card_image_of_injective _ ha]; simp
  let f : Equiv.Perm {x // x ∉ T} → Equiv.Perm S := fun σ => φ0 * Equiv.Perm.ofSubtype σ
  have hf : Function.Injective f := by
    intro σ τ hστ
    exact Equiv.Perm.ofSubtype_injective (mul_left_cancel hστ)
  have hmaps : ∀ σ, f σ ∈ Finset.univ.filter (fun φ : Equiv.Perm S => statePath φ r s = z) := by
    intro σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply ks_path_of
    intro i
    simp only [f, Equiv.Perm.mul_apply]
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem]
    · exact hφ0 i
    · simp only [T, Finset.mem_image, Finset.mem_univ, true_and, not_not]; exact ⟨i, rfl⟩
  have hcard : (Fintype.card S - r).factorial ≤
      (Finset.univ.filter (fun φ : Equiv.Perm S => statePath φ r s = z)).card := by
    have h1 : Fintype.card (Equiv.Perm {x // x ∉ T}) = (Fintype.card S - r).factorial := by
      rw [Fintype.card_perm]
      congr 1
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hT]
    rw [← h1, ← Finset.card_univ]
    exact Finset.card_le_card_of_injOn f (fun σ _ => hmaps σ) (fun x _ y _ h => hf h)
  rw [Fintype.card_perm, ← Nat.factorial_mul_descFactorial hr]
  calc (Fintype.card S - r).factorial * (Fintype.card S).descFactorial r
      ≤ (Finset.univ.filter (fun φ : Equiv.Perm S => statePath φ r s = z)).card
        * Fintype.card S ^ r :=
        Nat.mul_le_mul hcard (Nat.descFactorial_le_pow _ _)

theorem ks_eq12 {S G : Type} [AddCommGroup G] [Fintype G] [Fintype S] [DecidableEq S]
    [Nonempty S] (r : ℕ) (hr : 1 ≤ r) (Out : S → G) (hOut : IsBalanced Out)
    (h : (Fin r → G) → ℝ) (h0 : ∀ k, 0 ≤ h k) (h1 : ∀ k, h k ≤ 1) :
    (∀ s : S,
      (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ * ∑ φ : Equiv.Perm S, h (KS Out r φ s)
        ≤ alphaMean h + (r : ℝ) * ((r : ℝ) - 1) / (Fintype.card S : ℝ)) ∧
    meanMu Out h ≤ alphaMean h + (r : ℝ) * ((r : ℝ) - 1) / (Fintype.card S : ℝ) := by
  classical
  have key : ∀ s : S,
      (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ * ∑ φ : Equiv.Perm S, h (KS Out r φ s)
        ≤ alphaMean h + (r : ℝ) * ((r : ℝ) - 1) / (Fintype.card S : ℝ) := by
    intro s
    set N : ℝ := (Fintype.card (Equiv.Perm S) : ℝ)
    set n : ℝ := (Fintype.card S : ℝ)
    set P : ℝ := n ^ r
    have hn : 0 < n := by simp [n, Fintype.card_pos]
    have hN : 0 < N := by simp [N, Fintype.card_pos]
    have hP : 0 < P := pow_pos hn r
    let c : (Fin r → S) → ℕ := fun z =>
      (Finset.univ.filter (fun φ : Equiv.Perm S => statePath φ r s = z)).card
    have hfib : ∑ φ : Equiv.Perm S, h (KS Out r φ s) = ∑ z, (c z : ℝ) * htilde Out h z := by
      rw [← Finset.sum_fiberwise Finset.univ (fun φ : Equiv.Perm S => statePath φ r s)
        (fun φ => h (KS Out r φ s))]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [Finset.sum_congr rfl (g := fun _ => htilde Out h z)]
      · rw [Finset.sum_const, nsmul_eq_mul]
      · intro φ hφ
        simp only [Finset.mem_filter] at hφ
        rw [← hφ.2]; rfl
    have hcsum : ∑ z, (c z : ℝ) = N := by
      have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm S)))
        (t := Finset.univ) (f := fun φ => statePath φ r s) (by intro _ _; simp)
      simp only [N, c]
      rw [Finset.card_univ] at this
      exact_mod_cast this.symm
    have hpt : ∀ z, (c z : ℝ) * htilde Out h z ≤ N / P * htilde Out h z + ((c z : ℝ) - N / P)
        + N / P * (if IsGood s z then 0 else 1) := by
      intro z
      have hh0 : 0 ≤ htilde Out h z := h0 _
      have hh1 : htilde Out h z ≤ 1 := h1 _
      have hNP : 0 ≤ N / P := div_nonneg hN.le hP.le
      split_ifs with hg
      · have hc : N / P ≤ c z := by
          rw [div_le_iff₀ hP]
          have := ks_good_count r s z hg
          simp only [N, P, n, c]; exact_mod_cast this
        nlinarith
      · have hc : 0 ≤ (c z : ℝ) := by positivity
        nlinarith
    have hsum := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) => hpt z)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcsum,
      ← Finset.mul_sum, ← Finset.mul_sum, ks_sum_htilde r Out hOut h] at hsum
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
    have hng := ks_nongood r s
    have hng' : (Finset.univ.filter (fun z : Fin r → S => ¬ IsGood s z)).card =
        ∑ z : Fin r → S, (if IsGood s z then (0:ℝ) else 1) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    rw [← hng'] at hsum
    have hcastr : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub hr]; simp
    have hng2 : ((Finset.univ.filter (fun z : Fin r → S => ¬ IsGood s z)).card : ℝ) * n
        ≤ (r : ℝ) * ((r : ℝ) - 1) * P := by
      rw [← hcastr]; simp only [P, n]; exact_mod_cast hng
    rw [hfib]
    replace hsum : ∑ z, (c z : ℝ) * htilde Out h z ≤ N / P * (P * alphaMean h) + (N - N)
        + N / P * ((Finset.univ.filter (fun z : Fin r → S => ¬ IsGood s z)).card : ℝ) := by
      refine hsum.trans (le_of_eq ?_)
      simp only [P, n, Fintype.card_fun, Fintype.card_fin]
      push_cast
      field_simp
    set M : ℝ := ((Finset.univ.filter (fun z : Fin r → S => ¬ IsGood s z)).card : ℝ)
    set A := alphaMean h
    have : N⁻¹ * (N / P * (P * A) + (N - N) + N / P * M) = A + M / P := by
      field_simp; ring
    calc N⁻¹ * ∑ z, (c z : ℝ) * htilde Out h z
        ≤ N⁻¹ * (N / P * (P * A) + (N - N) + N / P * M) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le)
      _ = A + M / P := this
      _ ≤ A + (r : ℝ) * ((r : ℝ) - 1) / n := by
          have : M / P ≤ (r : ℝ) * ((r : ℝ) - 1) / n := by
            rw [div_le_div_iff₀ hP hn]; exact hng2
          linarith
  refine ⟨key, ?_⟩
  have hn : (0:ℝ) < Fintype.card S := by simp [Fintype.card_pos]
  unfold meanMu avgX
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ s : S, ∑ φ : Equiv.Perm S,
        (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ * ((Fintype.card S : ℝ)⁻¹ * h (KS Out r φ s))
      = ∑ s : S, (Fintype.card S : ℝ)⁻¹ * ((Fintype.card (Equiv.Perm S) : ℝ)⁻¹ *
          ∑ φ : Equiv.Perm S, h (KS Out r φ s)) := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun φ _ => ?_)
        ring
    _ ≤ ∑ s : S, (Fintype.card S : ℝ)⁻¹ *
          (alphaMean h + (r : ℝ) * ((r : ℝ) - 1) / (Fintype.card S : ℝ)) :=
        Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (key s)
          (inv_nonneg.mpr hn.le))
    _ = alphaMean h + (r : ℝ) * ((r : ℝ) - 1) / (Fintype.card S : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

theorem ks_lemma32 {S G : Type} [AddCommGroup G] [Fintype G] [Fintype S] [DecidableEq S]
    [Nonempty S] (r : ℕ) (hr : 1 ≤ r) (Out : S → G) (hOut : IsBalanced Out)
    (h : (Fin r → G) → ℝ) (h0 : ∀ k, 0 ≤ h k) (h1 : ∀ k, h k ≤ 1) (u : ℝ) (hu : 0 ≤ u) :
    ({φ : Equiv.Perm S | avgX Out h φ >
        (Real.exp 1 - 1) * alphaMean h + 2 * (r : ℝ) ^ 2 / (Fintype.card S : ℝ) * (u + 1)}.ncard
        : ℝ)
      ≤ Real.exp (-u) * (Fintype.card (Equiv.Perm S) : ℝ) := by
  classical
  have hn : (0:ℝ) < (Fintype.card S : ℝ) := by simp [Fintype.card_pos]
  have hN : (0:ℝ) < (Fintype.card (Equiv.Perm S) : ℝ) := by simp [Fintype.card_pos]
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  set n : ℝ := (Fintype.card S : ℝ)
  set N : ℝ := (Fintype.card (Equiv.Perm S) : ℝ)
  set α := alphaMean h
  set c : ℝ := 2 * (r : ℝ) ^ 2 / n with hcdef
  have hc : 0 < c := by positivity
  set θ : ℝ := n / (2 * (r : ℝ) ^ 2) with hθdef
  have hθ : 0 < θ := by positivity
  have hcθ : 2 * (r : ℝ) ^ 2 * θ / n = 1 := by rw [hθdef]; field_simp
  set t : ℝ := (Real.exp 1 - 1) * α + c * (u + 1)
  set A := Finset.univ.filter (fun φ : Equiv.Perm S => avgX Out h φ > t)
  have hA : {φ : Equiv.Perm S | avgX Out h φ > t} = ↑A := by ext; simp [A]
  rw [hA, Set.ncard_coe_finset]
  -- Markov
  have hmark : (A.card : ℝ) * Real.exp (θ * t) ≤ N * mgfF Out h θ := by
    simp only [mgfF, N]
    rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
    calc (A.card : ℝ) * Real.exp (θ * t) = ∑ φ ∈ A, Real.exp (θ * t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ φ ∈ A, Real.exp (θ * avgX Out h φ) := by
          refine Finset.sum_le_sum (fun φ hφ => ?_)
          simp only [A, Finset.mem_filter] at hφ
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hφ.2.le hθ.le)
      _ ≤ ∑ φ, Real.exp (θ * avgX Out h φ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => (Real.exp_pos _).le)
  have hlogF := (ks_logF r hr Out hOut h h0 h1 θ hθ.le).2.2.2
  rw [hcθ] at hlogF
  have hμ := (ks_eq12 r hr Out hOut h h0 h1).2
  have hFpos := ks_F_pos Out h θ
  -- exponent bound
  have he : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9; linarith
  have he1 : 0 ≤ Real.exp 1 - 1 := by
    have := Real.add_one_le_exp (1:ℝ); linarith
  have hkey : Real.log (mgfF Out h θ) - θ * t ≤ -u := by
    have h2 : meanMu Out h * n / (2 * (r : ℝ) ^ 2) * (Real.exp 1 - 1)
        ≤ (α + (r : ℝ) * ((r : ℝ) - 1) / n) * n / (2 * (r : ℝ) ^ 2) * (Real.exp 1 - 1) := by
      apply mul_le_mul_of_nonneg_right _ he1
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hμ hn.le
    have h3 : (α + (r : ℝ) * ((r : ℝ) - 1) / n) * n / (2 * (r : ℝ) ^ 2) * (Real.exp 1 - 1)
        - θ * t = (r - 1) / (2 * r) * (Real.exp 1 - 1) - (u + 1) := by
      simp only [t, c, θ]
      field_simp
      ring
    have h4 : ((r:ℝ) - 1) / (2 * r) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h5 : ((r:ℝ) - 1) / (2 * r) * (Real.exp 1 - 1) ≤ 1 / 2 * (Real.exp 1 - 1) :=
      mul_le_mul_of_nonneg_right h4 he1
    linarith
  have hfin : (A.card : ℝ) ≤ Real.exp (Real.log (mgfF Out h θ) - θ * t) * N := by
    rw [Real.exp_sub, Real.exp_log hFpos, div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _)]
    linarith
  calc (A.card : ℝ) ≤ Real.exp (Real.log (mgfF Out h θ) - θ * t) * N := hfin
    _ ≤ Real.exp (-u) * N :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hkey) hN.le

open KeySchedules.Iterative

lemma ks_cons_snoc {I : Interface} (D : DetAdversary I) (σ : Transcript I) (e : I.Q × I.R) :
    D.Consistent (σ ++ [e]) ↔ D.Consistent σ ∧ D.next σ = some e.1 := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have := h ⟨i.val, by have := i.isLt; simp only [List.length_append, List.length_singleton]; omega⟩
      simp only [List.get_eq_getElem] at this ⊢
      rw [List.take_append_of_le_length (by omega), List.getElem_append_left i.isLt] at this
      exact this
    · have := h ⟨σ.length, by simp⟩
      simp only [List.get_eq_getElem] at this
      rw [List.take_append_of_le_length le_rfl, List.take_length] at this
      simpa using this
  · rintro ⟨h1, h2⟩ i
    obtain ⟨i, hi⟩ := i
    simp only [List.length_append, List.length_singleton] at hi
    simp only [List.get_eq_getElem]
    rcases Nat.lt_or_ge i σ.length with hlt | hge
    · rw [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt]
      exact h1 ⟨i, hlt⟩
    · have : i = σ.length := by omega
      subst this
      rw [List.take_append_of_le_length le_rfl, List.take_length]
      simpa using h2

lemma ks_qc_snoc {I : Interface} (σ : Transcript I) (e : I.Q × I.R) (o : I.ι) :
    queryCount (σ ++ [e]) o = queryCount σ o + if I.oracleOf e.1 = o then 1 else 0 := by
  simp only [queryCount, List.countP_append]
  congr 1
  simp [List.countP_cons]

lemma ks_qc_sum {I : Interface} (τ : Transcript I) : ∑ o, queryCount τ o = τ.length := by
  induction τ using List.reverseRecOn with
  | nil => simp [queryCount]
  | append_singleton σ e ih =>
    simp only [ks_qc_snoc, Finset.sum_add_distrib, ih, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, List.length_append, List.length_singleton]

lemma ks_cons_within {I : Interface} (D : DetAdversary I) (q : ℕ) (hD : D.WithinBudget q)
    (τ : Transcript I) (hτ : D.Consistent τ) : WithinQueries τ q := by
  induction τ using List.reverseRecOn with
  | nil => intro o; simp [queryCount]
  | append_singleton σ e ih =>
    obtain ⟨h1, h2⟩ := (ks_cons_snoc D σ e).mp hτ
    have hb := hD σ e.1 h1 h2
    intro o
    rw [ks_qc_snoc]
    split_ifs with ho
    · subst ho; omega
    · have := ih h1 o; omega

lemma ks_cons_len {I : Interface} (D : DetAdversary I) (q : ℕ) (hD : D.WithinBudget q)
    (τ : Transcript I) (hτ : D.Consistent τ) : τ.length ≤ q * Fintype.card I.ι := by
  rw [← ks_qc_sum]
  have := ks_cons_within D q hD τ hτ
  calc ∑ o, queryCount τ o ≤ ∑ _o : I.ι, q := Finset.sum_le_sum (fun o _ => this o)
    _ = q * Fintype.card I.ι := by simp [mul_comm]

/-- the finset of transcripts of length ≤ M. -/
noncomputable def ksT (I : Interface) (M : ℕ) : Finset (Transcript I) :=
  (List.finite_length_le (I.Q × I.R) M).toFinset

lemma ks_mem_T {I : Interface} (M : ℕ) (τ : Transcript I) : τ ∈ ksT I M ↔ τ.length ≤ M := by
  simp [ksT]

open Classical in
lemma ks_sumComplete_eq {I : Interface} (D : DetAdversary I) (q : ℕ) (hD : D.WithinBudget q)
    (f : Transcript I → ℝ) :
    D.sumComplete f = ∑ τ ∈ ksT I (q * Fintype.card I.ι), if D.Complete τ then f τ else 0 := by
  unfold DetAdversary.sumComplete
  apply tsum_eq_sum
  intro τ hτ
  rw [ks_mem_T] at hτ
  rw [if_neg]
  intro hc
  exact hτ (ks_cons_len D q hD τ hc.1)

open Classical in
lemma ks_ext_le {I : Interface} (D : DetAdversary I) (q : ℕ) (hD : D.WithinBudget q)
    (S : System I) :
    ∀ k : ℕ, ∀ σ : Transcript I, D.Consistent σ → σ.length + k = q * Fintype.card I.ι + 1 →
      ∑ τ ∈ (ksT I (q * Fintype.card I.ι)).filter (fun τ => D.Complete τ ∧ σ <+: τ), S.prob τ
        ≤ S.prob σ := by
  set M := q * Fintype.card I.ι
  intro k
  induction k with
  | zero =>
    intro σ hσ hk
    have := ks_cons_len D q hD σ hσ
    omega
  | succ k ih =>
    intro σ hσ hk
    rcases hnx : D.next σ with _ | x
    · -- only σ itself
      have hsub : (ksT I M).filter (fun τ => D.Complete τ ∧ σ <+: τ) ⊆ {σ} := by
        intro τ hτ
        simp only [Finset.mem_filter] at hτ
        obtain ⟨_, ⟨hc, hn⟩, hp⟩ := hτ
        simp only [Finset.mem_singleton]
        by_contra hne
        have hlt : σ.length < τ.length := by
          rcases lt_or_eq_of_le hp.length_le with h | h
          · exact h
          · exact absurd (hp.eq_of_length h).symm hne
        have := hc ⟨σ.length, hlt⟩
        rw [← List.prefix_iff_eq_take.mp hp] at this
        rw [hnx] at this
        simp at this
      calc _ ≤ ∑ τ ∈ ({σ} : Finset (Transcript I)), S.prob τ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun τ _ _ => S.prob_nonneg τ)
        _ = S.prob σ := by simp
    · -- branch over the response
      have hsub : (ksT I M).filter (fun τ => D.Complete τ ∧ σ <+: τ) ⊆
          Finset.univ.biUnion (fun y : I.R =>
            (ksT I M).filter (fun τ => D.Complete τ ∧ σ ++ [(x, y)] <+: τ)) := by
        intro τ hτ
        simp only [Finset.mem_filter] at hτ
        obtain ⟨hT, ⟨hc, hn⟩, hp⟩ := hτ
        have hlt : σ.length < τ.length := by
          rcases lt_or_eq_of_le hp.length_le with h | h
          · exact h
          · have := hp.eq_of_length h; subst this; rw [hnx] at hn; simp at hn
        have hcx := hc ⟨σ.length, hlt⟩
        rw [← List.prefix_iff_eq_take.mp hp, hnx] at hcx
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        refine ⟨(τ.get ⟨σ.length, hlt⟩).2, hT, ⟨hc, hn⟩, ?_⟩
        have hx : x = (τ.get ⟨σ.length, hlt⟩).1 := Option.some.inj hcx
        rw [hx]
        rw [List.prefix_iff_eq_take]
        simp only [List.length_append, List.length_singleton]
        rw [List.take_succ, ← List.prefix_iff_eq_take.mp hp]
        simp [List.getElem?_eq_getElem hlt]
      have hdisj : (↑(Finset.univ : Finset I.R) : Set I.R).PairwiseDisjoint (fun y : I.R =>
            (ksT I M).filter (fun τ => D.Complete τ ∧ σ ++ [(x, y)] <+: τ)) := by
        intro y _ y' _ hyy'
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro τ h1 h2
        simp only [Finset.mem_filter] at h1 h2
        have e1 := h1.2.2
        have e2 := h2.2.2
        have hlen : (σ ++ [(x, y)]).length = (σ ++ [(x, y')]).length := by simp
        have := (List.prefix_of_prefix_length_le e1 e2 hlen.le).eq_of_length hlen
        simp at this
        exact hyy' this
      calc _ ≤ ∑ τ ∈ Finset.univ.biUnion (fun y : I.R =>
            (ksT I M).filter (fun τ => D.Complete τ ∧ σ ++ [(x, y)] <+: τ)), S.prob τ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun τ _ _ => S.prob_nonneg τ)
        _ = ∑ y : I.R, ∑ τ ∈ (ksT I M).filter (fun τ => D.Complete τ ∧ σ ++ [(x, y)] <+: τ),
              S.prob τ := Finset.sum_biUnion hdisj
        _ ≤ ∑ y : I.R, S.prob (σ ++ [(x, y)]) := by
            refine Finset.sum_le_sum (fun y _ => ih _ ?_ ?_)
            · exact (ks_cons_snoc D σ (x, y)).mpr ⟨hσ, hnx⟩
            · simp only [List.length_append, List.length_singleton]; omega
        _ = S.prob σ := S.prob_extend σ x

open Classical in
lemma ks_ext_eq {I : Interface} (D : DetAdversary I) (q : ℕ) (hD : D.WithinBudget q)
    (S : System I) :
    ∀ k : ℕ, ∀ σ : Transcript I, D.Consistent σ → σ.length + k = q * Fintype.card I.ι + 1 →
      ∑ τ ∈ (ksT I (q * Fintype.card I.ι)).filter (fun τ => D.Complete τ ∧ σ <+: τ), S.prob τ
        = S.prob σ := by
  set M := q * Fintype.card I.ι
  intro k
  induction k with
  | zero =>
    intro σ hσ hk
    have := ks_cons_len D q hD σ hσ
    omega
  | succ k ih =>
    intro σ hσ hk
    rcases hnx : D.next σ with _ | x
    · -- only σ itself
      have hsub : (ksT I M).filter (fun τ => D.Complete τ ∧ σ <+: τ) ⊆ {σ} := by
        intro τ hτ
        simp only [Finset.mem_filter] at hτ
        obtain ⟨_, ⟨hc, hn⟩, hp⟩ := hτ
        simp only [Finset.mem_singleton]
        by_contra hne
        have hlt : σ.length < τ.length := by
          rcases lt_or_eq_of_le hp.length_le with h | h
          · exact h
          · exact absurd (hp.eq_of_length h).symm hne
        have := hc ⟨σ.length, hlt⟩
        rw [← List.prefix_iff_eq_take.mp hp] at this
        rw [hnx] at this
        simp at this
      have hsup : ({σ} : Finset (Transcript I)) ⊆
          (ksT I M).filter (fun τ => D.Complete τ ∧ σ <+: τ) := by
        intro τ hτ
        simp only [Finset.mem_singleton] at hτ
        subst hτ
        simp only [Finset.mem_filter, ks_mem_T]
        exact ⟨ks_cons_len D q hD _ hσ, ⟨hσ, hnx⟩, List.prefix_refl _⟩
      rw [Finset.Subset.antisymm hsub hsup]
      simp
    · -- branch over the response
      have hsub : (ksT I M).filter (fun τ => D.Complete τ ∧ σ <+: τ) ⊆
          Finset.univ.biUnion (fun y : I.R =>
            (ksT I M).filter (fun τ => D.Complete τ ∧ σ ++ [(x, y)] <+: τ)) := by
        intro τ hτ
        simp only [Finset.mem_filter] at hτ
        obtain ⟨hT, ⟨hc, hn⟩, hp⟩ := hτ
        have hlt : σ.length < τ.length := by
          rcases lt_or_eq_of_le hp.length_le with h | h
          · exact h
          · have := hp.eq_of_length h; subst this; rw [hnx] at hn; simp at hn
        have hcx := hc ⟨σ.length, hlt⟩
        rw [← List.prefix_iff_eq_take.mp hp, hnx] at hcx
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        refine ⟨(τ.get ⟨σ.length, hlt⟩).2, hT, ⟨hc, hn⟩, ?_⟩
        have hx : x = (τ.get ⟨σ.length, hlt⟩).1 := Option.some.inj hcx
        rw [hx]
        rw [List.prefix_iff_eq_take]
        simp only [List.length_append, List.length_singleton]
        rw [List.take_succ, ← List.prefix_iff_eq_take.mp hp]
        simp [List.getElem?_eq_getElem hlt]
      have hdisj : (↑(Finset.univ : Finset I.R) : Set I.R).PairwiseDisjoint (fun y : I.R =>
            (ksT I M).filter (fun τ => D.Complete τ ∧ σ ++ [(x, y)] <+: τ)) := by
        intro y _ y' _ hyy'
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro τ h1 h2
        simp only [Finset.mem_filter] at h1 h2
        have e1 := h1.2.2
        have e2 := h2.2.2
        have hlen : (σ ++ [(x, y)]).length = (σ ++ [(x, y')]).length := by simp
        have := (List.prefix_of_prefix_length_le e1 e2 hlen.le).eq_of_length hlen
        simp at this
        exact hyy' this
      have hsup : Finset.univ.biUnion (fun y : I.R =>
            (ksT I M).filter (fun τ => D.Complete τ ∧ σ ++ [(x, y)] <+: τ)) ⊆
          (ksT I M).filter (fun τ => D.Complete τ ∧ σ <+: τ) := by
        intro τ hτ
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at hτ ⊢
        obtain ⟨y, hT, hc, hp⟩ := hτ
        exact ⟨hT, hc, (List.prefix_append σ [(x, y)]).trans hp⟩
      calc _ = ∑ τ ∈ Finset.univ.biUnion (fun y : I.R =>
            (ksT I M).filter (fun τ => D.Complete τ ∧ σ ++ [(x, y)] <+: τ)), S.prob τ := by
            rw [Finset.Subset.antisymm hsub hsup]
        _ = ∑ y : I.R, ∑ τ ∈ (ksT I M).filter (fun τ => D.Complete τ ∧ σ ++ [(x, y)] <+: τ),
              S.prob τ := Finset.sum_biUnion hdisj
        _ = ∑ y : I.R, S.prob (σ ++ [(x, y)]) := by
            refine Finset.sum_congr rfl (fun y _ => ih _ ?_ ?_)
            · exact (ks_cons_snoc D σ (x, y)).mpr ⟨hσ, hnx⟩
            · simp only [List.length_append, List.length_singleton]; omega
        _ = S.prob σ := S.prob_extend σ x

open Classical in
lemma ks_total_eq {I : Interface} (D : DetAdversary I) (q : ℕ) (hD : D.WithinBudget q)
    (S : System I) : D.sumComplete S.prob = 1 := by
  rw [ks_sumComplete_eq D q hD]
  have := ks_ext_eq D q hD S (q * Fintype.card I.ι + 1) [] (fun i => absurd i.isLt (by simp))
    (by simp)
  rw [S.prob_nil] at this
  rw [← this, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  simp [List.nil_prefix]

open Classical in
lemma ks_total_le {I : Interface} (D : DetAdversary I) (q : ℕ) (hD : D.WithinBudget q)
    (S : System I) : D.sumComplete S.prob ≤ 1 := by
  rw [ks_sumComplete_eq D q hD]
  have := ks_ext_le D q hD S (q * Fintype.card I.ι + 1) [] (fun i => absurd i.isLt (by simp))
    (by simp)
  rw [S.prob_nil] at this
  refine le_trans (le_of_eq ?_) this
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  simp [List.nil_prefix]

lemma ks_pos_part_le {α : Type} (bad : Set α) (g : α → ℝ) (x : α) (P0 P1 : ℝ)
    (h0 : 0 ≤ P0) (h1 : 0 ≤ P1) (hg : 0 < P0 → 0 ≤ g x)
    (hr : 0 < P0 → x ∉ bad → (1 - g x) * P0 ≤ P1) :
    max (P0 - P1) 0 ≤ P0 * gStar bad g x := by
  rcases h0.lt_or_eq with hp | hp
  · unfold gStar
    split_ifs with hb
    · rw [mul_one]; exact max_le (by linarith) h0
    · have := hr hp hb
      have hg' := hg hp
      apply max_le
      · rcases le_total 1 (g x) with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
      · exact mul_nonneg h0 (le_min zero_le_one hg')
  · rw [← hp]; simp; linarith

open Classical in
lemma ks_lemma21 {I : Interface} {Aux : Type} [Fintype Aux] (S0 S1 : System I)
    (P0 P1 : Transcript I → Aux → ℝ) (hP0 : ∀ τ a, 0 ≤ P0 τ a) (hP1 : ∀ τ a, 0 ≤ P1 τ a)
    (hS0 : ∀ τ, ∑ a, P0 τ a = S0.prob τ) (hS1 : ∀ τ, ∑ a, P1 τ a = S1.prob τ)
    (allowed : Set (Transcript I)) (bad : Set (Transcript I × Aux))
    (g : Transcript I × Aux → ℝ)
    (hg : ∀ τ ∈ allowed, ∀ a, 0 < P0 τ a → 0 ≤ g (τ, a))
    (hratio : ∀ τ ∈ allowed, ∀ a, 0 < P0 τ a → (τ, a) ∉ bad →
      (1 - g (τ, a)) * P0 τ a ≤ P1 τ a)
    (q : ℕ) (A : Adversary I) (hA : A.WithinBudget q)
    (hAllowed : ∀ i τ, (A.strat i).Complete τ → τ ∈ allowed) :
    advantage S0.prob S1.prob A
        ≤ A.sumComplete (fun τ => ∑ a, P0 τ a * gStar bad g (τ, a)) := by
  set F : Transcript I → ℝ := fun τ => ∑ a, P0 τ a * gStar bad g (τ, a)
  have hD : ∀ i, |(A.strat i).accept S1.prob - (A.strat i).accept S0.prob|
      ≤ (A.strat i).sumComplete F := by
    intro i
    set D := A.strat i
    have hDb := hA i
    set T := ksT I (q * Fintype.card I.ι)
    have e0 := ks_total_eq D q hDb S0
    have e1 := ks_total_eq D q hDb S1
    unfold DetAdversary.accept
    rw [ks_sumComplete_eq D q hDb] at e0 e1 ⊢
    rw [ks_sumComplete_eq D q hDb, ks_sumComplete_eq D q hDb]
    set dp : Transcript I → ℝ := fun τ => max (S0.prob τ - S1.prob τ) 0
    have hdp : ∀ τ, D.Complete τ → dp τ ≤ F τ := by
      intro τ hc
      have hal := hAllowed i τ hc
      simp only [dp, F, ← hS0, ← hS1, ← Finset.sum_sub_distrib]
      calc max (∑ a, (P0 τ a - P1 τ a)) 0 ≤ ∑ a, max (P0 τ a - P1 τ a) 0 := by
            apply max_le
            · exact Finset.sum_le_sum (fun a _ => le_max_left _ _)
            · exact Finset.sum_nonneg (fun a _ => le_max_right _ _)
        _ ≤ ∑ a, P0 τ a * gStar bad g (τ, a) :=
            Finset.sum_le_sum (fun a _ => ks_pos_part_le bad g (τ, a) _ _ (hP0 τ a) (hP1 τ a)
              (hg τ hal a) (hratio τ hal a))
    have hsum0 : ∑ τ ∈ T, (if D.Complete τ then S0.prob τ - S1.prob τ else 0) = 0 := by
      have : ∑ τ ∈ T, (if D.Complete τ then S0.prob τ - S1.prob τ else 0)
          = ∑ τ ∈ T, (if D.Complete τ then S0.prob τ else 0)
            - ∑ τ ∈ T, (if D.Complete τ then S1.prob τ else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun τ _ => ?_)
        split_ifs <;> ring
      rw [this, e0, e1]; ring
    rw [abs_le]
    constructor
    · -- acc1 - acc0 ≥ -Σ dp
      rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
      calc ∑ τ ∈ T, ((if D.Complete τ then (if D.out τ = true then S0.prob τ else 0) else 0)
            - (if D.Complete τ then (if D.out τ = true then S1.prob τ else 0) else 0))
          ≤ ∑ τ ∈ T, (if D.Complete τ then dp τ else 0) := by
            refine Finset.sum_le_sum (fun τ _ => ?_)
            split_ifs <;> simp [dp]
        _ ≤ ∑ τ ∈ T, (if D.Complete τ then F τ else 0) := by
            refine Finset.sum_le_sum (fun τ _ => ?_)
            split_ifs with hc
            · exact hdp τ hc
            · exact le_rfl
    · rw [← Finset.sum_sub_distrib]
      calc ∑ τ ∈ T, ((if D.Complete τ then (if D.out τ = true then S1.prob τ else 0) else 0)
            - (if D.Complete τ then (if D.out τ = true then S0.prob τ else 0) else 0))
          ≤ ∑ τ ∈ T, ((if D.Complete τ then dp τ else 0)
              - (if D.Complete τ then S0.prob τ - S1.prob τ else 0)) := by
            refine Finset.sum_le_sum (fun τ _ => ?_)
            split_ifs <;> simp [dp] <;>
              first | linarith [le_max_left (S0.prob τ - S1.prob τ) 0,
                le_max_right (S0.prob τ - S1.prob τ) 0] | skip
        _ = ∑ τ ∈ T, (if D.Complete τ then dp τ else 0) := by
            rw [Finset.sum_sub_distrib, hsum0, sub_zero]
        _ ≤ ∑ τ ∈ T, (if D.Complete τ then F τ else 0) := by
            refine Finset.sum_le_sum (fun τ _ => ?_)
            split_ifs with hc
            · exact hdp τ hc
            · exact le_rfl
  unfold advantage Adversary.accept Adversary.sumComplete
  rw [← Finset.sum_sub_distrib]
  calc |∑ i, (A.weight i * (A.strat i).accept S1.prob - A.weight i * (A.strat i).accept S0.prob)|
      ≤ ∑ i, |A.weight i * (A.strat i).accept S1.prob - A.weight i * (A.strat i).accept S0.prob| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, A.weight i * (A.strat i).sumComplete F := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (A.weight_nonneg i)]
        exact mul_le_mul_of_nonneg_left (hD i) (A.weight_nonneg i)

lemma ks_D_mono {I : Interface} (D : DetAdversary I) (q : ℕ) (hD : D.WithinBudget q)
    (f f' : Transcript I → ℝ) (hff : ∀ τ, D.Complete τ → f τ ≤ f' τ) :
    D.sumComplete f ≤ D.sumComplete f' := by
  classical
  rw [ks_sumComplete_eq D q hD, ks_sumComplete_eq D q hD]
  refine Finset.sum_le_sum (fun τ _ => ?_)
  split_ifs with hc
  · exact hff τ hc
  · exact le_rfl

lemma ks_D_lin {I : Interface} (D : DetAdversary I) (q : ℕ) (hD : D.WithinBudget q)
    (f f' : Transcript I → ℝ) (a b : ℝ) :
    D.sumComplete (fun τ => a * f τ + b * f' τ) = a * D.sumComplete f + b * D.sumComplete f' := by
  classical
  rw [ks_sumComplete_eq D q hD, ks_sumComplete_eq D q hD, ks_sumComplete_eq D q hD,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  split_ifs <;> ring

lemma ks_A_mono {I : Interface} (A : Adversary I) (q : ℕ) (hA : A.WithinBudget q)
    (f f' : Transcript I → ℝ) (hff : ∀ i τ, (A.strat i).Complete τ → f τ ≤ f' τ) :
    A.sumComplete f ≤ A.sumComplete f' := by
  unfold Adversary.sumComplete
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (ks_D_mono _ q (hA i) f f' (hff i)) (A.weight_nonneg i))

lemma ks_A_lin {I : Interface} (A : Adversary I) (q : ℕ) (hA : A.WithinBudget q)
    (f f' : Transcript I → ℝ) (a b : ℝ) :
    A.sumComplete (fun τ => a * f τ + b * f' τ) = a * A.sumComplete f + b * A.sumComplete f' := by
  unfold Adversary.sumComplete
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [ks_D_lin _ q (hA i)]; ring

lemma ks_A_total {I : Interface} (A : Adversary I) (q : ℕ) (hA : A.WithinBudget q)
    (S : System I) : A.sumComplete S.prob ≤ 1 := by
  unfold Adversary.sumComplete
  calc ∑ i, A.weight i * (A.strat i).sumComplete S.prob ≤ ∑ i, A.weight i * 1 :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
          (ks_total_le _ q (hA i) S) (A.weight_nonneg i))
    _ = 1 := by simp [A.weight_sum]

lemma ks_within_len {I : Interface} (q : ℕ) (τ : Transcript I) (hτ : WithinQueries τ q) :
    τ.length ≤ q * Fintype.card I.ι := by
  rw [← ks_qc_sum]
  calc ∑ o, queryCount τ o ≤ ∑ _o : I.ι, q := Finset.sum_le_sum (fun o _ => hτ o)
    _ = q * Fintype.card I.ι := by simp [mul_comm]

theorem solution {I : Interface} {S G : Type} [AddCommGroup G] [Fintype G] [Fintype S]
    [DecidableEq S] [Nonempty S] (r : ℕ) (hr : 1 ≤ r) (Out : S → G) (hOut : IsBalanced Out)
    (E : KeyedGame I (Fin r → G)) (q : ℕ) (bad : Set (Transcript I × (Fin r → G)))
    (g : Transcript I × (Fin r → G) → ℝ) (hcert : E.IsExpCert q bad g)
    (lam : ℝ) (hlam : 0 < lam) :
    ({φ : Equiv.Perm S | ∃ A : Adversary I, A.WithinBudget q ∧
        (E.comp (KS Out r φ)).adv A >
          (Real.exp 1 - 1) * E.delta bad g A
            + 2 * (r : ℝ) ^ 2 / (Fintype.card S : ℝ)
              * (Real.log ((Tq E.ideal q).ncard : ℝ) + lam + 1)}.ncard : ℝ)
      ≤ Real.exp (-lam) * (Fintype.card (Equiv.Perm S) : ℝ) := by
  classical
  set M := q * Fintype.card I.ι
  have hn : (0:ℝ) < (Fintype.card S : ℝ) := by simp [Fintype.card_pos]
  have hKpos : (0:ℝ) < (Fintype.card (Fin r → G) : ℝ) := by simp [Fintype.card_pos]
  set TF := (ksT I M).filter (fun τ => τ ∈ Tq E.ideal q)
  have hTq : Tq E.ideal q = ↑TF := by
    ext τ
    simp only [TF, Finset.coe_filter, Set.mem_setOf_eq, ks_mem_T]
    constructor
    · intro h; exact ⟨ks_within_len q τ h.2, h⟩
    · intro h; exact h.2
  have hnil : ([] : Transcript I) ∈ TF := by
    simp only [TF, Finset.mem_filter, ks_mem_T, List.length_nil, zero_le, true_and]
    refine ⟨by rw [E.ideal.prob_nil]; norm_num, fun o => by simp [queryCount]⟩
  have hTFpos : (1:ℝ) ≤ TF.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, hnil⟩
  set u := Real.log (TF.card : ℝ) + lam with hudef
  have hu : 0 ≤ u := by
    have := Real.log_nonneg hTFpos; rw [hudef]; linarith
  set c : ℝ := 2 * (r : ℝ) ^ 2 / (Fintype.card S : ℝ) with hcdef
  have hc : 0 ≤ c := by positivity
  -- test functions
  let hf : Transcript I → (Fin r → G) → ℝ := fun τ k => max 0 (gStar bad g (τ, k))
  have hf0 : ∀ τ k, 0 ≤ hf τ k := fun τ k => le_max_left _ _
  have hgs1 : ∀ x, gStar bad g x ≤ 1 := by
    intro x; unfold gStar; split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hf1 : ∀ τ k, hf τ k ≤ 1 := fun τ k => max_le zero_le_one (hgs1 _)
  have hgs0 : ∀ τ ∈ Tq E.ideal q, ∀ k, 0 ≤ gStar bad g (τ, k) := by
    intro τ hτ k
    have hpos : 0 < E.idealAux τ k := by
      simp only [KeyedGame.idealAux]; exact mul_pos (inv_pos.mpr hKpos) hτ.1
    have := (hcert τ k hτ.2 hpos).1
    unfold gStar; split_ifs
    · exact zero_le_one
    · exact le_min zero_le_one this
  have hfeq : ∀ τ ∈ Tq E.ideal q, ∀ k, hf τ k = gStar bad g (τ, k) :=
    fun τ hτ k => max_eq_right (hgs0 τ hτ k)
  -- bad set for φ
  let Bτ : Transcript I → Finset (Equiv.Perm S) := fun τ =>
    Finset.univ.filter (fun φ => avgX Out (hf τ) φ > (Real.exp 1 - 1) * alphaMean (hf τ)
      + c * (u + 1))
  have hBτ : ∀ τ, ((Bτ τ).card : ℝ) ≤ Real.exp (-u) * (Fintype.card (Equiv.Perm S) : ℝ) := by
    intro τ
    have := ks_lemma32 r hr Out hOut (hf τ) (hf0 τ) (hf1 τ) u hu
    have e : {φ : Equiv.Perm S | avgX Out (hf τ) φ >
        (Real.exp 1 - 1) * alphaMean (hf τ) + 2 * (r : ℝ) ^ 2 / (Fintype.card S : ℝ) * (u + 1)}
        = ↑(Bτ τ) := by ext; simp [Bτ, c]
    rw [e, Set.ncard_coe_finset] at this
    exact this
  -- main implication
  have hmain : ∀ φ : Equiv.Perm S, φ ∉ TF.biUnion Bτ → ∀ A : Adversary I, A.WithinBudget q →
      (E.comp (KS Out r φ)).adv A ≤ (Real.exp 1 - 1) * E.delta bad g A + c * (u + 1) := by
    intro φ hφ A hA
    have hgood : ∀ τ ∈ TF, avgX Out (hf τ) φ ≤ (Real.exp 1 - 1) * alphaMean (hf τ)
        + c * (u + 1) := by
      intro τ hτ
      by_contra hcon
      apply hφ
      simp only [Finset.mem_biUnion]
      exact ⟨τ, hτ, by simp only [Bτ, Finset.mem_filter, Finset.mem_univ, true_and]; linarith⟩
    -- the real system of the composed game
    let S1 : System I :=
      { prob := (E.comp (KS Out r φ)).realProb
        prob_nonneg := fun τ => by
          simp only [KeyedGame.realProb]
          exact mul_nonneg (by positivity)
            (Finset.sum_nonneg (fun k _ => (E.comp (KS Out r φ) |>.real k).prob_nonneg τ))
        prob_nil := by
          simp only [KeyedGame.realProb, KeyedGame.comp, System.prob_nil, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, mul_one]
          exact inv_mul_cancel₀ hn.ne'
        prob_extend := fun τ x => by
          simp only [KeyedGame.realProb]
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl (fun k _ => (E.comp (KS Out r φ) |>.real k).prob_extend τ x) }
    let P0 : Transcript I → S → ℝ := fun τ _ => (Fintype.card S : ℝ)⁻¹ * E.ideal.prob τ
    let P1 : Transcript I → S → ℝ := fun τ s =>
      (Fintype.card S : ℝ)⁻¹ * (E.real (KS Out r φ s)).prob τ
    let bad' : Set (Transcript I × S) := {x | (x.1, KS Out r φ x.2) ∈ bad}
    let g' : Transcript I × S → ℝ := fun x => g (x.1, KS Out r φ x.2)
    have L := ks_lemma21 E.ideal S1 P0 P1
      (fun τ a => mul_nonneg (by positivity) (E.ideal.prob_nonneg τ))
      (fun τ a => mul_nonneg (by positivity) ((E.real _).prob_nonneg τ))
      (fun τ => by simp [P0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
      (fun τ => by simp only [P1, S1, KeyedGame.realProb, KeyedGame.comp, Finset.mul_sum])
      {τ | WithinQueries τ q} bad' g'
      (fun τ hτ a ha => by
        have hp : 0 < E.ideal.prob τ := by
          simp only [P0] at ha
          exact pos_of_mul_pos_right ha (by positivity)
        have hpos : 0 < E.idealAux τ (KS Out r φ a) := by
          simp only [KeyedGame.idealAux]; exact mul_pos (inv_pos.mpr hKpos) hp
        exact (hcert τ _ hτ hpos).1)
      (fun τ hτ a ha hb => by
        have hp : 0 < E.ideal.prob τ := by
          simp only [P0] at ha
          exact pos_of_mul_pos_right ha (by positivity)
        have hpos : 0 < E.idealAux τ (KS Out r φ a) := by
          simp only [KeyedGame.idealAux]; exact mul_pos (inv_pos.mpr hKpos) hp
        have := (hcert τ _ hτ hpos).2 hb
        simp only [KeyedGame.idealAux, KeyedGame.realAux] at this
        simp only [P0, P1, g']
        have h2 := mul_le_mul_of_nonneg_left this
          (by positivity : (0:ℝ) ≤ (Fintype.card (Fin r → G) : ℝ) * (Fintype.card S : ℝ)⁻¹)
        have e1 : (Fintype.card (Fin r → G) : ℝ) * (Fintype.card S : ℝ)⁻¹ *
            ((1 - g (τ, KS Out r φ a)) * ((Fintype.card (Fin r → G) : ℝ)⁻¹ * E.ideal.prob τ))
            = (1 - g (τ, KS Out r φ a)) * ((Fintype.card S : ℝ)⁻¹ * E.ideal.prob τ) := by
          field_simp
        have e2 : (Fintype.card (Fin r → G) : ℝ) * (Fintype.card S : ℝ)⁻¹ *
            ((Fintype.card (Fin r → G) : ℝ)⁻¹ * (E.real (KS Out r φ a)).prob τ)
            = (Fintype.card S : ℝ)⁻¹ * (E.real (KS Out r φ a)).prob τ := by
          field_simp
        rw [e1, e2] at h2
        exact h2)
      q A hA (fun i τ hc => ks_cons_within _ q (hA i) τ hc.1)
    have hadv : (E.comp (KS Out r φ)).adv A = advantage E.ideal.prob S1.prob A := rfl
    rw [hadv]
    refine L.trans ?_
    -- compare with the bound
    have hcmp : A.sumComplete (fun τ => ∑ a, P0 τ a * gStar bad' g' (τ, a))
        ≤ A.sumComplete (fun τ => (Real.exp 1 - 1) *
            (∑ k : Fin r → G, E.idealAux τ k * gStar bad g (τ, k)) + (c * (u + 1)) * E.ideal.prob τ) := by
      apply ks_A_mono A q hA
      intro i τ hcτ
      have hW : WithinQueries τ q := ks_cons_within _ q (hA i) τ hcτ.1
      rcases (E.ideal.prob_nonneg τ).lt_or_eq with hp | hp
      · have hTq' : τ ∈ Tq E.ideal q := ⟨hp, hW⟩
        have hτTF : τ ∈ TF := by rw [hTq] at hTq'; exact hTq'
        have hg1 := hgood τ hτTF
        have eL : ∑ a, P0 τ a * gStar bad' g' (τ, a) = E.ideal.prob τ * avgX Out (hf τ) φ := by
          simp only [P0, avgX, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [hfeq τ hTq']
          have : gStar bad' g' (τ, s) = gStar bad g (τ, KS Out r φ s) := by
            simp [gStar, bad', g']
          rw [this]; ring
        have eR : ∑ k : Fin r → G, E.idealAux τ k * gStar bad g (τ, k) = E.ideal.prob τ * alphaMean (hf τ) := by
          simp only [KeyedGame.idealAux, alphaMean, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [hfeq τ hTq']; ring
        rw [eL, eR]
        have := mul_le_mul_of_nonneg_left hg1 hp.le
        nlinarith
      · have eL : ∑ a, P0 τ a * gStar bad' g' (τ, a) = 0 := by
          simp only [P0]; rw [← hp]; simp
        have eR : ∑ k : Fin r → G, E.idealAux τ k * gStar bad g (τ, k) = 0 := by
          simp only [KeyedGame.idealAux]
          rw [show E.ideal.prob τ = 0 from hp.symm]; simp
        rw [eL, eR, ← hp]; simp
    refine hcmp.trans ?_
    rw [ks_A_lin A q hA]
    have htot := ks_A_total A q hA E.ideal
    have hcu : 0 ≤ c * (u + 1) := by positivity
    have : (c * (u + 1)) * A.sumComplete E.ideal.prob ≤ c * (u + 1) := by
      have := mul_le_mul_of_nonneg_left htot hcu; linarith
    unfold KeyedGame.delta
    linarith
  -- union bound
  have hsub : {φ : Equiv.Perm S | ∃ A : Adversary I, A.WithinBudget q ∧
        (E.comp (KS Out r φ)).adv A >
          (Real.exp 1 - 1) * E.delta bad g A
            + 2 * (r : ℝ) ^ 2 / (Fintype.card S : ℝ)
              * (Real.log ((Tq E.ideal q).ncard : ℝ) + lam + 1)} ⊆ ↑(TF.biUnion Bτ) := by
    intro φ hφ
    by_contra hnot
    obtain ⟨A, hA, hgt⟩ := hφ
    have := hmain φ hnot A hA
    rw [hTq, Set.ncard_coe_finset] at hgt
    rw [hcdef, hudef] at this
    linarith
  calc ({φ : Equiv.Perm S | ∃ A : Adversary I, A.WithinBudget q ∧
        (E.comp (KS Out r φ)).adv A >
          (Real.exp 1 - 1) * E.delta bad g A
            + 2 * (r : ℝ) ^ 2 / (Fintype.card S : ℝ)
              * (Real.log ((Tq E.ideal q).ncard : ℝ) + lam + 1)}.ncard : ℝ)
      ≤ ((TF.biUnion Bτ).card : ℝ) := by
        have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        rw [Set.ncard_coe_finset] at this
        exact_mod_cast this
    _ ≤ ∑ τ ∈ TF, ((Bτ τ).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ τ ∈ TF, Real.exp (-u) * (Fintype.card (Equiv.Perm S) : ℝ) :=
        Finset.sum_le_sum (fun τ _ => hBτ τ)
    _ = Real.exp (-lam) * (Fintype.card (Equiv.Perm S) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hTF0 : (0:ℝ) < TF.card := by linarith
        have : Real.exp (-u) = Real.exp (-lam) / TF.card := by
          rw [hudef, neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hTF0]
          ring
        rw [this, div_eq_mul_inv]
        have h' : (TF.card : ℝ) * (TF.card : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hTF0.ne'
        linear_combination (Real.exp (-lam) * (Fintype.card (Equiv.Perm S) : ℝ)) * h'
