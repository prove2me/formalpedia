-- Prove2me | solution 1 for YoungConventions.Perturbed.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:01:52.178502+00:00
-- url     : https://prove2.me/submissions/3f64679c-920d-481a-98cb-c4e80a3f363c

import Mathlib
import Definitions.hex_db.hex_83.Def_YoungConventions_Perturbed_FiniteChain
import Definitions.hex_77.hex_ad.Def_YoungConventions_Perturbed_InTree
import Definitions.hex_14.hex_ee.Def_YoungConventions_Perturbed_RegularPerturbation
import Definitions.hex_33.hex_49.Def_YoungConventions_Perturbed_StochasticPotential

open Filter Topology Finset

namespace YC2Aux

open YoungConventions.Perturbed

/-! ### EReal helpers -/

lemma coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [sum_cons, sum_cons, EReal.coe_add, ih]

/-- A lower bound for a finite sum of nonnegative infima, from bounds on all strict upper
approximations. -/
lemma ereal_le_sum_of {ι : Type*} (s : Finset ι) (m : ι → EReal) (hm : ∀ i ∈ s, 0 ≤ m i)
    (c : EReal) (h : ∀ b : ι → EReal, (∀ i ∈ s, m i < b i) → c ≤ ∑ i ∈ s, b i) :
    c ≤ ∑ i ∈ s, m i := by
  classical
  by_cases ht : ∃ i ∈ s, m i = ⊤
  · obtain ⟨i, hi, hti⟩ := ht
    rw [← add_sum_erase _ _ hi, hti, EReal.top_add_of_ne_bot]
    · exact le_top
    · exact ne_bot_of_le_ne_bot EReal.zero_ne_bot
        (sum_nonneg fun k hk => hm k (mem_of_mem_erase hk))
  push Not at ht
  have hreal : ∀ i ∈ s, m i = ((m i).toReal : EReal) := fun i hi =>
    (EReal.coe_toReal (ht i hi) (ne_bot_of_le_ne_bot EReal.zero_ne_bot (hm i hi))).symm
  have hsum : ∑ i ∈ s, m i = ((∑ i ∈ s, (m i).toReal : ℝ) : EReal) := by
    rw [coe_sum]; exact sum_congr rfl hreal
  rw [hsum]
  have key : ∀ δ : ℝ, 0 < δ →
      c ≤ ((∑ i ∈ s, (m i).toReal + s.card * δ : ℝ) : EReal) := by
    intro δ hδ
    have := h (fun i => (((m i).toReal + δ : ℝ) : EReal)) (fun i hi => by
      rw [hreal i hi, EReal.coe_lt_coe_iff, EReal.toReal_coe]; linarith)
    rw [← coe_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at this
    exact this
  induction c using EReal.rec with
  | bot => exact bot_le
  | top =>
    have := key 1 one_pos
    rw [top_le_iff] at this
    exact absurd this (EReal.coe_ne_top _)
  | coe c =>
    rw [EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hc1 : (0 : ℝ) < s.card + 1 := by positivity
    have := key (ε / (s.card + 1)) (div_pos hε hc1)
    rw [EReal.coe_le_coe_iff] at this
    have h2 : (s.card : ℝ) * (ε / (s.card + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ hc1]; nlinarith
    linarith

/-! ### Generic in-tree lemmas -/

section Trees

variable {V : Type*}

/-- `RN E ρ n v`: `v` reaches `ρ` by at most `n` steps of `E`. -/
def RN (E : V → V → Prop) (ρ : V) : ℕ → V → Prop
  | 0, v => v = ρ
  | n + 1, v => v = ρ ∨ ∃ w, E v w ∧ RN E ρ n w

lemma rn_of_rtg {E : V → V → Prop} {ρ v : V} (h : Relation.ReflTransGen E v ρ) :
    ∃ n, RN E ρ n v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head hvw _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, Or.inr ⟨_, hvw, hn⟩⟩

/-- A relation in which every vertex reaches `ρ` contains a spanning in-tree rooted at `ρ`. -/
lemma exists_inTree (ρ : V) (E : V → V → Prop) (h : ∀ v, Relation.ReflTransGen E v ρ) :
    ∃ τ : V → V, IsInTree ρ τ ∧ ∀ v, v ≠ ρ → E v (τ v) := by
  classical
  have hex : ∀ v, ∃ n, RN E ρ n v := fun v => rn_of_rtg (h v)
  have hstep : ∀ v, v ≠ ρ → ∃ w, E v w ∧ Nat.find (hex w) < Nat.find (hex v) := by
    intro v hv
    have hs := Nat.find_spec (hex v)
    rcases hk : Nat.find (hex v) with _ | k
    · rw [hk] at hs; exact absurd hs hv
    · rw [hk] at hs
      rcases hs with h1 | ⟨w, hw, hwk⟩
      · exact absurd h1 hv
      · exact ⟨w, hw, by have := Nat.find_min' (hex w) hwk; omega⟩
  choose! f hf using hstep
  let τ : V → V := fun v => if v = ρ then ρ else f v
  refine ⟨τ, ⟨by simp [τ], ?_⟩, fun v hv => by simp only [τ, if_neg hv]; exact (hf v hv).1⟩
  intro v
  suffices H : ∀ m v, Nat.find (hex v) ≤ m → ∃ n, τ^[n] v = ρ from H _ v le_rfl
  intro m
  induction m with
  | zero =>
    intro v hv
    have hs := Nat.find_spec (hex v)
    rw [show Nat.find (hex v) = 0 by omega] at hs
    exact ⟨0, hs⟩
  | succ m ih =>
    intro v hv
    by_cases hvρ : v = ρ
    · exact ⟨0, hvρ⟩
    · have h1 : τ v = f v := if_neg hvρ
      have h2 := (hf v hvρ).2
      obtain ⟨n, hn⟩ := ih (τ v) (by rw [h1]; omega)
      exact ⟨n + 1, by rw [Function.iterate_succ_apply]; exact hn⟩

lemma iter_stay {ρ : V} {τ : V → V} (h : τ ρ = ρ) {v : V} {n m : ℕ} (hn : τ^[n] v = ρ)
    (hm : n ≤ m) : τ^[m] v = ρ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm, Function.iterate_add_apply, hn, Function.iterate_fixed h]

lemma no_cycle {ρ : V} {τ : V → V} (hT : IsInTree ρ τ) {u : V} {m : ℕ}
    (hu : τ^[m + 1] u = u) : u = ρ := by
  obtain ⟨n, hn⟩ := hT.2 u
  have hp : Function.IsPeriodicPt τ (m + 1) u := hu
  have := (hp.mul_const n).eq
  rw [← this]
  exact iter_stay hT.1 hn (by nlinarith)

lemma tree_ind {ρ : V} {τ : V → V} (hT : IsInTree ρ τ) (Q : V → Prop)
    (h : ∀ v, (v ≠ ρ → Q (τ v)) → Q v) (v : V) : Q v := by
  obtain ⟨n, hn⟩ := hT.2 v
  induction n generalizing v with
  | zero => exact h v (fun hv => absurd hn hv)
  | succ n ih =>
    exact h v (fun _ => ih (τ v) (by rwa [Function.iterate_succ_apply] at hn))

lemma iter_avoid {τ τ' : V → V} {S : Set V} (hS : ∀ v, v ∉ S → τ' v = τ v) {v : V} {n : ℕ}
    (h : ∀ k < n, τ^[k] v ∉ S) : ∀ k ≤ n, τ'^[k] v = τ^[k] v := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
      hS _ (h k (by omega))]

lemma iter_avoid_all {τ τ' : V → V} {S : Set V} (hS : ∀ v, v ∉ S → τ' v = τ v) {v : V}
    (h : ∀ k, τ^[k] v ∉ S) (k : ℕ) : τ'^[k] v = τ^[k] v :=
  iter_avoid hS (fun k _ => h k) k le_rfl

lemma reroute {ρ : V} {τ τ' : V → V} (hT : IsInTree ρ τ) (S : Set V)
    (hS : ∀ v, v ∉ S → τ' v = τ v) (hρ : τ' ρ = ρ) (hreach : ∀ s ∈ S, ∃ n, τ'^[n] s = ρ) :
    IsInTree ρ τ' := by
  classical
  refine ⟨hρ, fun v => ?_⟩
  by_cases hP : ∃ k, τ^[k] v ∈ S
  · have hk0 : τ^[Nat.find hP] v ∈ S := Nat.find_spec hP
    have hlt : ∀ k < Nat.find hP, τ^[k] v ∉ S := fun k hk => Nat.find_min hP hk
    have := iter_avoid hS hlt _ le_rfl
    obtain ⟨n, hn⟩ := hreach _ hk0
    exact ⟨n + Nat.find hP, by rw [Function.iterate_add_apply, this, hn]⟩
  · push Not at hP
    obtain ⟨n, hn⟩ := hT.2 v
    exact ⟨n, by rw [iter_avoid_all hS hP n, hn]⟩

lemma sum_pairs_le {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    [DecidableEq V] (s : Finset V) (τ : V → V) (F : Finset (V × V))
    (hF : ∀ v ∈ s, (v, τ v) ∈ F) (c : V → V → M) (hc : ∀ a b, 0 ≤ c a b) :
    ∑ v ∈ s, c v (τ v) ≤ ∑ e ∈ F, c e.1 e.2 := by
  rw [← Finset.sum_image (f := fun e : V × V => c e.1 e.2) (s := s) (g := fun v => (v, τ v))
    (by intro a _ b _ h; exact (Prod.ext_iff.1 h).1)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 he
    exact hF v hv
  · intro e _ _; exact hc _ _

end Trees

/-! ### Elimination of bad transient vertices and contraction to classes -/

section Elim

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem eliminate (D : V → Prop) (d : V → V → EReal) (ρ : V) (hρ : D ρ)
    (hd0 : ∀ a b, 0 ≤ d a b) (htri : ∀ a b c, d a c ≤ d a b + d b c)
    (hz : ∀ u, ¬ D u → ∃ z, D z ∧ d u z = 0) :
    ∀ τ, IsInTree ρ τ → ∃ τ', IsInTree ρ τ' ∧ (∀ w, ¬ D w → D (τ' w) ∧ d w (τ' w) = 0) ∧
      ∑ v ∈ univ.erase ρ, d v (τ' v) ≤ ∑ v ∈ univ.erase ρ, d v (τ v) := by
  classical
  let bad : (V → V) → Finset V := fun τ =>
    univ.filter (fun w => ¬ D w ∧ ¬ (D (τ w) ∧ d w (τ w) = 0))
  intro τ hT
  generalize hN : (bad τ).card = N
  induction N using Nat.strong_induction_on generalizing τ with
  | _ N ih =>
  by_cases hgood : ∀ w, ¬ D w → D (τ w) ∧ d w (τ w) = 0
  · exact ⟨τ, hT, hgood, le_rfl⟩
  push Not at hgood
  obtain ⟨u, hu, hbad⟩ := hgood
  have hbad' : ¬ (D (τ u) ∧ d u (τ u) = 0) := fun h => (hbad h.1) h.2
  obtain ⟨z, hzD, hz0⟩ := hz u hu
  have huρ : u ≠ ρ := fun h => hu (h ▸ hρ)
  have hzu : z ≠ u := fun h => hu (h ▸ hzD)
  have huB : u ∈ bad τ := by
    simp only [bad, mem_filter, mem_univ, true_and]; exact ⟨hu, hbad'⟩
  suffices hmove : ∃ τ1, IsInTree ρ τ1 ∧
      ∑ v ∈ univ.erase ρ, d v (τ1 v) ≤ ∑ v ∈ univ.erase ρ, d v (τ v) ∧ bad τ1 ⊂ bad τ by
    obtain ⟨τ1, hT1, hc1, hb1⟩ := hmove
    obtain ⟨τ2, h2, h2g, h2c⟩ := ih _ (hN ▸ card_lt_card hb1) τ1 hT1 rfl
    exact ⟨τ2, h2, h2g, h2c.trans hc1⟩
  by_cases hsub : ∃ n, τ^[n] z = u
  · -- `z` lies below `u`: reroute `u` to `z` and the child `v0` of `u` above `z` to `τ u`
    have hn0 : τ^[Nat.find hsub] z = u := Nat.find_spec hsub
    have hmin : ∀ k < Nat.find hsub, τ^[k] z ≠ u := fun k hk => Nat.find_min hsub hk
    have hpos : Nat.find hsub ≠ 0 := by
      intro h0; rw [h0] at hn0; exact hzu hn0
    set n0 := Nat.find hsub with hn0def
    set v0 := τ^[n0 - 1] z with hv0def
    have hv0u : τ v0 = u := by
      have h' : τ (τ^[n0 - 1] z) = τ^[n0 - 1 + 1] z := (Function.iterate_succ_apply' τ _ z).symm
      rw [hv0def, h', Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos)]
      exact hn0
    have hv0ne : v0 ≠ u := hmin _ (by omega)
    have hv0ρ : v0 ≠ ρ := by
      intro h; apply huρ; rw [← hv0u, h, hT.1]
    let τ1 : V → V := Function.update (Function.update τ u z) v0 (τ u)
    have h1u : τ1 u = z := by
      simp only [τ1, Function.update_of_ne hv0ne.symm, Function.update_self]
    have h1v0 : τ1 v0 = τ u := by simp only [τ1, Function.update_self]
    have h1o : ∀ w, w ≠ u → w ≠ v0 → τ1 w = τ w := by
      intro w h1 h2
      simp only [τ1, Function.update_of_ne h2, Function.update_of_ne h1]
    let S : Set V := {w | w = u ∨ w = v0}
    have hS : ∀ w, w ∉ S → τ1 w = τ w := by
      intro w hw
      simp only [S, Set.mem_setOf_eq, not_or] at hw
      exact h1o w hw.1 hw.2
    -- the path from `τ u` avoids `S`
    have havoid : ∀ k, τ^[k] (τ u) ∉ S := by
      intro k hk
      rcases hk with hk | hk
      · apply huρ; apply no_cycle hT (m := k)
        rw [Function.iterate_succ_apply]; exact hk
      · apply huρ; apply no_cycle hT (m := k + 1)
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hk, hv0u]
    have hr_tu : ∃ n, τ1^[n] (τ u) = ρ := by
      obtain ⟨n, hn⟩ := hT.2 (τ u)
      exact ⟨n, by rw [iter_avoid_all hS havoid n, hn]⟩
    have hr_v0 : ∃ n, τ1^[n] v0 = ρ := by
      obtain ⟨n, hn⟩ := hr_tu
      exact ⟨n + 1, by rw [Function.iterate_succ_apply, h1v0, hn]⟩
    have hr_z : ∃ n, τ1^[n] z = ρ := by
      have hzav : ∀ k < n0 - 1, τ^[k] z ∉ S := by
        intro k hk hkS
        rcases hkS with h | h
        · exact hmin k (by omega) h
        · apply hmin (k + 1) (by omega)
          rw [Function.iterate_succ_apply', h, hv0u]
      have := iter_avoid hS hzav _ le_rfl
      obtain ⟨n, hn⟩ := hr_v0
      exact ⟨n + (n0 - 1), by rw [Function.iterate_add_apply, this, ← hv0def, hn]⟩
    have hr_u : ∃ n, τ1^[n] u = ρ := by
      obtain ⟨n, hn⟩ := hr_z
      exact ⟨n + 1, by rw [Function.iterate_succ_apply, h1u, hn]⟩
    refine ⟨τ1, reroute hT S hS (h1o ρ huρ.symm hv0ρ.symm ▸ hT.1) ?_, ?_, ?_⟩
    · intro s hs
      rcases hs with rfl | rfl
      · exact hr_u
      · exact hr_v0
    · have key : ∀ f : V → EReal, ∑ v ∈ univ.erase ρ, f v =
          f u + (f v0 + ∑ v ∈ ((univ.erase ρ).erase u).erase v0, f v) := by
        intro f
        rw [add_sum_erase _ _ (mem_erase.2 ⟨hv0ne, mem_erase.2 ⟨hv0ρ, mem_univ _⟩⟩),
          add_sum_erase _ _ (mem_erase.2 ⟨huρ, mem_univ _⟩)]
      rw [key, key, h1u, h1v0, hv0u, hz0, zero_add]
      have hrest : ∑ v ∈ ((univ.erase ρ).erase u).erase v0, d v (τ1 v) =
          ∑ v ∈ ((univ.erase ρ).erase u).erase v0, d v (τ v) := by
        refine sum_congr rfl fun w hw => ?_
        have h1 := ne_of_mem_erase hw
        have h2 := ne_of_mem_erase (mem_of_mem_erase hw)
        rw [h1o w h2 h1]
      rw [hrest]
      calc d v0 (τ u) + ∑ v ∈ ((univ.erase ρ).erase u).erase v0, d v (τ v)
          ≤ (d v0 u + d u (τ u)) + ∑ v ∈ ((univ.erase ρ).erase u).erase v0, d v (τ v) :=
            add_le_add (htri _ _ _) le_rfl
        _ = d u (τ u) + (d v0 u + ∑ v ∈ ((univ.erase ρ).erase u).erase v0, d v (τ v)) := by
            rw [add_comm (d v0 u), add_assoc]
    · rw [Finset.ssubset_iff_of_subset]
      · refine ⟨u, huB, ?_⟩
        simp [bad, h1u, hzD, hz0]
      · intro w hw
        simp only [bad, mem_filter, mem_univ, true_and] at hw ⊢
        by_cases hwu : w = u
        · subst hwu; simp [h1u, hzD, hz0] at hw
        by_cases hwv : w = v0
        · subst hwv
          refine ⟨hw.1, ?_⟩
          rw [hv0u]; exact fun h => hu h.1
        · rw [h1o w hwu hwv] at hw; exact hw
  · -- `z` is not below `u`: reroute `u` to `z`
    push Not at hsub
    let τ1 : V → V := Function.update τ u z
    have h1u : τ1 u = z := by simp [τ1]
    have h1o : ∀ w, w ≠ u → τ1 w = τ w := fun w hw => by simp [τ1, hw]
    let S : Set V := {w | w = u}
    have hS : ∀ w, w ∉ S → τ1 w = τ w := fun w hw => h1o w hw
    have hr_z : ∃ n, τ1^[n] z = ρ := by
      obtain ⟨n, hn⟩ := hT.2 z
      exact ⟨n, by rw [iter_avoid_all hS (fun k => hsub k) n, hn]⟩
    refine ⟨τ1, reroute hT S hS ((h1o ρ huρ.symm).trans hT.1) ?_, ?_, ?_⟩
    · intro s hs
      simp only [S, Set.mem_setOf_eq] at hs
      subst hs
      obtain ⟨n, hn⟩ := hr_z
      exact ⟨n + 1, by rw [Function.iterate_succ_apply, h1u, hn]⟩
    · refine sum_le_sum fun w _ => ?_
      by_cases hwu : w = u
      · subst hwu; rw [h1u, hz0]; exact hd0 _ _
      · rw [h1o w hwu]
    · rw [Finset.ssubset_iff_of_subset]
      · refine ⟨u, huB, ?_⟩
        simp [bad, h1u, hzD, hz0]
      · intro w hw
        simp only [bad, mem_filter, mem_univ, true_and] at hw ⊢
        by_cases hwu : w = u
        · subst hwu; simp [h1u, hzD, hz0] at hw
        · rw [h1o w hwu] at hw; exact hw

theorem contract (D : V → Prop) (d : V → V → EReal) {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : V) (j : I) (cls : V → I) (R : I → I → EReal) (hρ : D ρ) (hclsρ : cls ρ = j)
    (hR0 : ∀ a b, 0 ≤ R a b) (hRd : ∀ v w, D v → D w → R (cls v) (cls w) ≤ d v w)
    (hsurj : ∀ i, ∃ v, D v ∧ cls v = i) (hd0 : ∀ a b, 0 ≤ d a b)
    (htri : ∀ a b c, d a c ≤ d a b + d b c)
    (τ : V → V) (hT : IsInTree ρ τ) (hg : ∀ w, ¬ D w → D (τ w) ∧ d w (τ w) = 0) :
    ∃ σ : I → I, IsInTree j σ ∧
      ∑ i ∈ univ.erase j, R i (σ i) ≤ ∑ v ∈ univ.erase ρ, d v (τ v) := by
  classical
  let nd : V → V := fun v => if D (τ v) then τ v else τ (τ v)
  have hnd : ∀ v, D (nd v) := by
    intro v; by_cases h : D (τ v)
    · simp only [nd, if_pos h]; exact h
    · simp only [nd, if_neg h]; exact (hg _ h).1
  have hndd : ∀ v, d v (nd v) ≤ d v (τ v) := by
    intro v; by_cases h : D (τ v)
    · simp only [nd, if_pos h]; exact le_rfl
    · simp only [nd, if_neg h]
      calc d v (τ (τ v)) ≤ d v (τ v) + d (τ v) (τ (τ v)) := htri _ _ _
        _ = d v (τ v) := by rw [(hg _ h).2, add_zero]
  let F : Finset (I × I) := ((univ.filter D).erase ρ).image (fun v => (cls v, cls (nd v)))
  let cl' : V → I := fun v => if D v then cls v else cls (τ v)
  have hreach : ∀ v, Relation.ReflTransGen (fun a b => (a, b) ∈ F) (cl' v) j := by
    refine tree_ind hT _ (fun v ih => ?_)
    by_cases hvρ : v = ρ
    · subst hvρ
      simp only [cl', if_pos hρ, hclsρ]
      exact Relation.ReflTransGen.refl
    have ih := ih hvρ
    by_cases hv : D v
    · have heq : cls (nd v) = cl' (τ v) := by
        by_cases h : D (τ v)
        · simp only [nd, cl', if_pos h]
        · simp only [nd, cl', if_neg h]
      have hcl : cl' v = cls v := by simp only [cl', if_pos hv]
      rw [hcl]
      refine Relation.ReflTransGen.head ?_ (heq ▸ ih)
      exact mem_image.2 ⟨v, mem_erase.2 ⟨hvρ, mem_filter.2 ⟨mem_univ _, hv⟩⟩, rfl⟩
    · have : cl' v = cl' (τ v) := by simp only [cl', if_neg hv, if_pos (hg v hv).1]
      rw [this]; exact ih
  obtain ⟨σ, hσ, hσF⟩ := exists_inTree j (fun a b => (a, b) ∈ F) (fun i => by
    obtain ⟨v, hv, rfl⟩ := hsurj i
    have := hreach v
    simp only [cl', if_pos hv] at this
    exact this)
  refine ⟨σ, hσ, ?_⟩
  calc ∑ i ∈ univ.erase j, R i (σ i) ≤ ∑ e ∈ F, R e.1 e.2 :=
        sum_pairs_le _ σ F (fun i hi => hσF i (ne_of_mem_erase hi)) R hR0
    _ ≤ ∑ v ∈ (univ.filter D).erase ρ, R (cls v) (cls (nd v)) :=
        Finset.sum_image_le_of_nonneg (fun _ _ => hR0 _ _)
    _ ≤ ∑ v ∈ (univ.filter D).erase ρ, d v (τ v) := by
        refine sum_le_sum fun v hv => ?_
        have hvD : D v := (mem_filter.1 (mem_of_mem_erase hv)).2
        exact (hRd v (nd v) hvD (hnd v)).trans (hndd v)
    _ ≤ ∑ v ∈ univ.erase ρ, d v (τ v) :=
        sum_le_sum_of_subset_of_nonneg (erase_subset_erase ρ (filter_subset _ _))
          (fun _ _ _ => hd0 _ _)

end Elim

/-! ### The Young setting -/

section Young

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma resistance_nonneg (P : ℝ → Matrix X X ℝ) (x y : X) : 0 ≤ resistance P x y := by
  unfold resistance
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact le_rfl

lemma pos_edge_zero {P0 : Matrix X X ℝ} (P : ℝ → Matrix X X ℝ) {a : ℝ}
    (hP : IsRegularPerturbation P0 P a) {x y : X} (h : 0 < P0 x y) :
    IsEdge P x y ∧ resistance P x y = 0 := by
  have ht := hP.tendsto x y
  refine ⟨ht.eventually (lt_mem_nhds h), ?_⟩
  have h0 : HasResistance P x y 0 := ⟨le_rfl, P0 x y, h, by simpa using ht⟩
  have hex : ∃ r, HasResistance P x y r := ⟨0, h0⟩
  unfold resistance
  rw [dif_pos hex]
  obtain ⟨hr0, c, hc, hlim⟩ := Classical.choose_spec hex
  by_contra hne
  have hr : 0 < Classical.choose hex := lt_of_le_of_ne hr0 (Ne.symm hne)
  have h1 : Tendsto (fun ε : ℝ => ε ^ Classical.choose hex) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => ε ^ Classical.choose hex) (𝓝 0)
        (𝓝 ((0 : ℝ) ^ Classical.choose hex)) :=
      (Real.continuousAt_rpow_const 0 _ (Or.inr hr.le)).tendsto
    rw [Real.zero_rpow hr.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := h1.mul hlim
  rw [zero_mul] at h2
  have h3 : Tendsto (fun ε => P ε x y) (𝓝[>] 0) (𝓝 0) := by
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← mul_assoc, ← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero, one_mul]
  have := tendsto_nhds_unique ht h3
  linarith

/-- Least resistance of a `G`-path from `v` to `w`. -/
noncomputable def dd (P : ℝ → Matrix X X ℝ) (v w : X) : EReal :=
  ⨅ (n : ℕ) (p : ℕ → X) (_ : IsGPath P v w n p), ((pathResistance P n p : ℝ) : EReal)

lemma pathRes_nonneg (P : ℝ → Matrix X X ℝ) (n : ℕ) (p : ℕ → X) :
    0 ≤ pathResistance P n p :=
  sum_nonneg fun _ _ => resistance_nonneg _ _ _

lemma dd_nonneg (P : ℝ → Matrix X X ℝ) (v w : X) : 0 ≤ dd P v w :=
  le_iInf fun n => le_iInf fun p => le_iInf fun _ =>
    EReal.coe_nonneg.2 (pathRes_nonneg P n p)

lemma dd_self (P : ℝ → Matrix X X ℝ) (v : X) : dd P v v ≤ 0 := by
  refine (iInf_le _ 0).trans <| (iInf_le _ (fun _ => v)).trans <|
    (iInf_le _ ⟨rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩).trans ?_
  simp [pathResistance]

lemma dd_edge (P : ℝ → Matrix X X ℝ) {v w : X} (h : IsEdge P v w) :
    dd P v w ≤ (resistance P v w : EReal) := by
  have hg : IsGPath P v w 1 (fun k => if k = 0 then v else w) := by
    refine ⟨by simp, by simp, fun k hk => ?_⟩
    obtain rfl : k = 0 := by omega
    simpa using h
  refine (iInf_le _ 1).trans <| (iInf_le _ (fun k => if k = 0 then v else w)).trans <|
    (iInf_le _ hg).trans ?_
  simp [pathResistance]

lemma gpath_concat (P : ℝ → Matrix X X ℝ) {u v w : X} {m n : ℕ} {p q : ℕ → X}
    (hp : IsGPath P u v m p) (hq : IsGPath P v w n q) :
    IsGPath P u w (m + n) (fun k => if k ≤ m then p k else q (k - m)) ∧
    pathResistance P (m + n) (fun k => if k ≤ m then p k else q (k - m)) =
      pathResistance P m p + pathResistance P n q := by
  have hc : ∀ k, m ≤ k → (if k ≤ m then p k else q (k - m)) = q (k - m) := by
    intro k hk
    split_ifs with h
    · obtain rfl : k = m := le_antisymm h hk
      rw [Nat.sub_self, hp.2.1, hq.1]
    · rfl
  refine ⟨⟨by simp [hp.1], by dsimp only; rw [hc _ (by omega), Nat.add_sub_cancel_left, hq.2.1], ?_⟩, ?_⟩
  · intro k hk
    by_cases hkm : k < m
    · simp only [if_pos hkm.le, if_pos (show k + 1 ≤ m by omega)]
      exact hp.2.2 k hkm
    · dsimp only
      rw [hc k (by omega), hc (k + 1) (by omega), show k + 1 - m = (k - m) + 1 by omega]
      exact hq.2.2 _ (by omega)
  · unfold pathResistance
    rw [sum_range_add]
    congr 1
    · refine sum_congr rfl fun k hk => ?_
      have hk := mem_range.1 hk
      simp only [if_pos hk.le, if_pos (show k + 1 ≤ m by omega)]
    · refine sum_congr rfl fun k _ => ?_
      dsimp only
      rw [hc (m + k) (by omega), hc (m + k + 1) (by omega), Nat.add_sub_cancel_left,
        show m + k + 1 - m = k + 1 by omega]

lemma dd_tri (P : ℝ → Matrix X X ℝ) (u v w : X) : dd P u w ≤ dd P u v + dd P v w := by
  have h := ereal_le_sum_of (univ : Finset (Fin 2)) ![dd P u v, dd P v w]
    (fun i _ => by fin_cases i <;> exact dd_nonneg _ _ _) (dd P u w) (fun b hb => ?_)
  · simpa [Fin.sum_univ_two] using h
  · have h0 := hb 0 (mem_univ _)
    have h1 := hb 1 (mem_univ _)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    unfold dd at h0 h1
    simp only [iInf_lt_iff] at h0 h1
    obtain ⟨m, p, hp, hpl⟩ := h0
    obtain ⟨n, q, hq, hql⟩ := h1
    obtain ⟨hpq, hres⟩ := gpath_concat P hp hq
    rw [Fin.sum_univ_two]
    calc dd P u w ≤ ((pathResistance P (m + n)
          (fun k => if k ≤ m then p k else q (k - m)) : ℝ) : EReal) :=
          (iInf_le _ (m + n)).trans <| (iInf_le _ _).trans (iInf_le _ hpq)
      _ = (pathResistance P m p : EReal) + (pathResistance P n q : EReal) := by
          rw [hres, EReal.coe_add]
      _ ≤ b 0 + b 1 := add_le_add hpl.le hql.le

lemma reaches_iff {A : Matrix X X ℝ} (hA : ∀ i j, 0 ≤ A i j) {v w : X} :
    Reaches A v w ↔ Relation.ReflTransGen (fun a b => 0 < A a b) v w := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing w with
    | zero =>
      rw [pow_zero, Matrix.one_apply] at hn
      split_ifs at hn with h
      · subst h; exact Relation.ReflTransGen.refl
      · exact absurd hn (lt_irrefl _)
    | succ n ih =>
      rw [pow_succ, Matrix.mul_apply] at hn
      obtain ⟨y, -, hy⟩ := Finset.exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ))
        (by simpa using hn)
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hy with ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact (ih h1).tail h2
      · exact absurd (hA _ _) (not_le.2 h2)
  · intro h
    induction h with
    | refl => exact ⟨0, by simp⟩
    | tail _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + 1, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      exact lt_of_lt_of_le (mul_pos hn hbc) (Finset.single_le_sum
        (f := fun y => (A ^ n) v y * A y _)
        (fun y _ => mul_nonneg (Matrix.pow_apply_nonneg hA n _ _) (hA _ _)) (mem_univ _))

lemma reaches_refl (A : Matrix X X ℝ) (v : X) : Reaches A v v := ⟨0, by simp⟩

lemma reaches_trans {A : Matrix X X ℝ} (hA : ∀ i j, 0 ≤ A i j) {u v w : X}
    (h1 : Reaches A u v) (h2 : Reaches A v w) : Reaches A u w :=
  (reaches_iff hA).2 (((reaches_iff hA).1 h1).trans ((reaches_iff hA).1 h2))

lemma exists_rec {A : Matrix X X ℝ} (hA : ∀ i j, 0 ≤ A i j) (u : X) :
    ∃ z, IsRecurrentState A z ∧ Reaches A u z := by
  classical
  let Rs : X → Finset X := fun y => univ.filter (fun z => Reaches A y z)
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image (Rs u) (fun y => (Rs y).card)
    ⟨u, by simp [Rs, reaches_refl]⟩
  have hy' : Reaches A u y := by simpa [Rs] using hy
  refine ⟨y, fun z hz => ?_, hy'⟩
  have hsub : Rs z ⊆ Rs y := fun t ht => by
    simp only [Rs, mem_filter, mem_univ, true_and] at ht ⊢
    exact reaches_trans hA hz ht
  have hzu : z ∈ Rs u := by
    simp only [Rs, mem_filter, mem_univ, true_and]
    exact reaches_trans hA hy' hz
  have heq := Finset.eq_of_subset_of_card_le hsub (hmin z hzu)
  have : y ∈ Rs z := heq ▸ (by simp [Rs, reaches_refl])
  simpa [Rs] using this

lemma mem_commClass {A : Matrix X X ℝ} {v w : X} :
    w ∈ commClass A v ↔ Reaches A v w ∧ Reaches A w v := by
  classical
  unfold commClass
  simp

lemma mem_class {A : Matrix X X ℝ} (hA : ∀ i j, 0 ≤ A i j) {C : Finset X}
    (hC : C ∈ recurrentClasses A) {x : X} (hx : x ∈ C) :
    IsRecurrentState A x ∧ commClass A x = C := by
  classical
  unfold recurrentClasses at hC
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hC
  have hr : IsRecurrentState A r := (Finset.mem_filter.1 hr).2
  have hx' := mem_commClass.1 hx
  refine ⟨fun y hy => reaches_trans hA (hr y (reaches_trans hA hx'.1 hy)) hx'.1, ?_⟩
  ext y
  rw [mem_commClass, mem_commClass]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨reaches_trans hA hx'.1 h1, reaches_trans hA h2 hx'.2⟩
  · rintro ⟨h1, h2⟩; exact ⟨reaches_trans hA hx'.2 h1, reaches_trans hA h2 hx'.1⟩

lemma commClass_mem {A : Matrix X X ℝ} {v : X} (h : IsRecurrentState A v) :
    commClass A v ∈ recurrentClasses A := by
  classical
  unfold recurrentClasses
  exact Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩

open Classical in
/-- The recurrent class of a recurrent state (a fixed default `j` otherwise). -/
noncomputable def cls (A : Matrix X X ℝ) (j : RecClass A) (v : X) : RecClass A :=
  if h : IsRecurrentState A v then ⟨commClass A v, commClass_mem h⟩ else j

lemma classRes_nonneg (P : ℝ → Matrix X X ℝ) (Ci Ck : Finset X) :
    0 ≤ classResistance P Ci Ck := by
  unfold classResistance
  exact le_iInf₂ fun v _ => le_iInf₂ fun w _ => dd_nonneg P v w

lemma classRes_le (P : ℝ → Matrix X X ℝ) {Ci Ck : Finset X} {v w : X} (hv : v ∈ Ci)
    (hw : w ∈ Ck) : classResistance P Ci Ck ≤ dd P v w := by
  unfold classResistance
  exact (iInf₂_le v hv).trans (iInf₂_le w hw)

lemma dd_zero_of_rtg {P0 : Matrix X X ℝ} {P : ℝ → Matrix X X ℝ} {a : ℝ}
    (hP : IsRegularPerturbation P0 P a) {u v : X}
    (h : Relation.ReflTransGen (fun x y => 0 < P0 x y) u v) : dd P u v ≤ 0 := by
  induction h with
  | refl => exact dd_self P _
  | tail _ hbc ih =>
    obtain ⟨he, hr⟩ := pos_edge_zero P hP hbc
    have h2 := dd_edge P he
    rw [hr] at h2
    calc _ ≤ _ := dd_tri P _ _ _
      _ ≤ (0 : EReal) + 0 := add_le_add ih (by simpa using h2)
      _ = 0 := add_zero 0

lemma rtg_of_path {V : Type*} {R : V → V → Prop} {n : ℕ} {p : ℕ → V}
    (h : ∀ k < n, R (p k) (p (k + 1))) : Relation.ReflTransGen R (p 0) (p n) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    exact (ih fun k hk => h k (by omega)).tail (h n (by omega))

theorem le_dir {P0 : Matrix X X ℝ} (hP0 : P0 ∈ Matrix.rowStochastic ℝ X)
    {P : ℝ → Matrix X X ℝ} {a : ℝ} (hP : IsRegularPerturbation P0 P a)
    (j : RecClass P0) (x : X) (hx : x ∈ j.1) :
    statePotential P x ≤ classPotential P0 P j := by
  classical
  have hA : ∀ i k, 0 ≤ P0 i k := fun i k => Matrix.nonneg_of_mem_rowStochastic hP0
  refine le_iInf₂ fun σ hσ => ?_
  refine ereal_le_sum_of _ _ (fun i _ => classRes_nonneg _ _ _) _ (fun b hb => ?_)
  have hex : ∀ i, ∃ q : X × X × ℕ × (ℕ → X), i ∈ univ.erase j →
      (q.1 ∈ i.1 ∧ q.2.1 ∈ (σ i).1 ∧ IsGPath P q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
        ((pathResistance P q.2.2.1 q.2.2.2 : ℝ) : EReal) < b i) := by
    intro i
    by_cases hi : i ∈ univ.erase j
    · have := hb i hi
      unfold classResistance at this
      simp only [iInf_lt_iff] at this
      obtain ⟨v, hv, w, hw, n, p, hp, hlt⟩ := this
      exact ⟨(v, w, n, p), fun _ => ⟨hv, hw, hp, hlt⟩⟩
    · exact ⟨(x, x, 0, fun _ => x), fun h => absurd h hi⟩
  choose q hq using hex
  set v : RecClass P0 → X := fun i => (q i).1
  set w : RecClass P0 → X := fun i => (q i).2.1
  set n : RecClass P0 → ℕ := fun i => (q i).2.2.1
  set p : RecClass P0 → ℕ → X := fun i => (q i).2.2.2
  have hv : ∀ i ∈ univ.erase j, v i ∈ i.1 := fun i hi => (hq i hi).1
  have hw : ∀ i ∈ univ.erase j, w i ∈ (σ i).1 := fun i hi => (hq i hi).2.1
  have hp : ∀ i ∈ univ.erase j, IsGPath P (v i) (w i) (n i) (p i) := fun i hi => (hq i hi).2.2.1
  -- the edge set: zero-resistance edges and the edges of the chosen paths
  let PE : Finset (X × X) := ((univ.erase j).sigma (fun i => range (n i))).image
    (fun q => (p q.1 q.2, p q.1 (q.2 + 1)))
  let E : X → X → Prop := fun a b => 0 < P0 a b ∨ (a, b) ∈ PE
  have hEedge : ∀ a b, E a b → IsEdge P a b := by
    rintro a b (h | h)
    · exact (pos_edge_zero P hP h).1
    · obtain ⟨⟨i, k⟩, hik, he⟩ := mem_image.1 h
      rw [mem_sigma, mem_range] at hik
      simp only [Prod.mk.injEq] at he
      rw [← he.1, ← he.2]
      exact (hp i hik.1).2.2 k hik.2
  have hpos : ∀ a b, Relation.ReflTransGen (fun x y => 0 < P0 x y) a b →
      Relation.ReflTransGen E a b := fun a b h => Relation.ReflTransGen.mono (r := fun x y => 0 < P0 x y) (p := E) (fun _ _ h => Or.inl h) a b h
  have hrec : ∀ i : RecClass P0, ∀ c, IsRecurrentState P0 c → commClass P0 c = i.1 →
      Relation.ReflTransGen E c x := by
    intro i
    refine tree_ind hσ (fun i => ∀ c, IsRecurrentState P0 c → commClass P0 c = i.1 →
      Relation.ReflTransGen E c x) (fun i ih => ?_) i
    intro c _ hcc
    by_cases hij : i = j
    · subst hij
      have : x ∈ commClass P0 c := hcc ▸ hx
      exact hpos _ _ ((reaches_iff hA).1 (mem_commClass.1 this).1)
    · have hi : i ∈ univ.erase j := mem_erase.2 ⟨hij, mem_univ _⟩
      have h1 : Relation.ReflTransGen E c (v i) := by
        have : v i ∈ commClass P0 c := hcc ▸ hv i hi
        exact hpos _ _ ((reaches_iff hA).1 (mem_commClass.1 this).1)
      have h2 : Relation.ReflTransGen E (v i) (w i) := by
        have := rtg_of_path (n := n i) (p := p i) (R := E) (fun k hk =>
          Or.inr (mem_image.2 ⟨⟨i, k⟩, mem_sigma.2 ⟨hi, mem_range.2 hk⟩, rfl⟩))
        rwa [(hp i hi).1, (hp i hi).2.1] at this
      obtain ⟨hwrec, hwc⟩ := mem_class hA (σ i).2 (hw i hi)
      exact h1.trans (h2.trans (ih hij (w i) hwrec hwc))
  have hall : ∀ c, Relation.ReflTransGen E c x := by
    intro c
    obtain ⟨z, hz, hcz⟩ := exists_rec hA c
    exact (hpos _ _ ((reaches_iff hA).1 hcz)).trans (hrec ⟨commClass P0 z, commClass_mem hz⟩ z hz rfl)
  obtain ⟨τ, hτ, hτE⟩ := exists_inTree x E hall
  have hG : IsGTree P x τ := ⟨hτ, fun c hc => hEedge _ _ (hτE c hc)⟩
  calc statePotential P x ≤ ((∑ c ∈ univ.erase x, resistance P c (τ c) : ℝ) : EReal) :=
        iInf₂_le τ hG
    _ ≤ ((∑ i ∈ univ.erase j, pathResistance P (n i) (p i) : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff]
        calc ∑ c ∈ univ.erase x, resistance P c (τ c)
            = ∑ c ∈ (univ.erase x).filter (fun c => (c, τ c) ∈ PE), resistance P c (τ c) := by
              rw [← sum_filter_add_sum_filter_not (univ.erase x) (fun c => (c, τ c) ∈ PE)]
              have : ∑ c ∈ (univ.erase x).filter (fun c => ¬ (c, τ c) ∈ PE),
                  resistance P c (τ c) = 0 := by
                refine sum_eq_zero fun c hc => ?_
                obtain ⟨hc1, hc2⟩ := mem_filter.1 hc
                rcases hτE c (ne_of_mem_erase hc1) with h | h
                · exact (pos_edge_zero P hP h).2
                · exact absurd h hc2
              rw [this, add_zero]
          _ ≤ ∑ e ∈ PE, resistance P e.1 e.2 :=
              sum_pairs_le _ τ PE (fun c hc => (mem_filter.1 hc).2) _ (resistance_nonneg P)
          _ ≤ ∑ q ∈ (univ.erase j).sigma (fun i => range (n i)),
                resistance P (p q.1 q.2) (p q.1 (q.2 + 1)) :=
              Finset.sum_image_le_of_nonneg (fun _ _ => resistance_nonneg P _ _)
          _ = ∑ i ∈ univ.erase j, pathResistance P (n i) (p i) := by
              rw [sum_sigma]; rfl
    _ = ∑ i ∈ univ.erase j, ((pathResistance P (n i) (p i) : ℝ) : EReal) := coe_sum _ _
    _ ≤ ∑ i ∈ univ.erase j, b i := sum_le_sum fun i hi => (hq i hi).2.2.2.le

theorem ge_dir {P0 : Matrix X X ℝ} (hP0 : P0 ∈ Matrix.rowStochastic ℝ X)
    {P : ℝ → Matrix X X ℝ} {a : ℝ} (hP : IsRegularPerturbation P0 P a)
    (j : RecClass P0) (x : X) (hx : x ∈ j.1) :
    classPotential P0 P j ≤ statePotential P x := by
  classical
  have hA : ∀ i k, 0 ≤ P0 i k := fun i k => Matrix.nonneg_of_mem_rowStochastic hP0
  have hxrec := (mem_class hA j.2 hx).1
  refine le_iInf₂ fun T hT => ?_
  have hz : ∀ u, ¬ IsRecurrentState P0 u → ∃ z, IsRecurrentState P0 z ∧ dd P u z = 0 := by
    intro u _
    obtain ⟨z, hz, huz⟩ := exists_rec hA u
    exact ⟨z, hz, le_antisymm (dd_zero_of_rtg hP ((reaches_iff hA).1 huz)) (dd_nonneg _ _ _)⟩
  obtain ⟨τ, hτ, hτg, hτc⟩ := eliminate (IsRecurrentState P0) (dd P) x hxrec (dd_nonneg P) (dd_tri P) hz T hT.1
  have hclsx : cls P0 j x = j := by
    unfold cls; rw [dif_pos hxrec]; exact Subtype.ext (mem_class hA j.2 hx).2
  have hRd : ∀ v w, IsRecurrentState P0 v → IsRecurrentState P0 w →
      classResistance P (cls P0 j v).1 (cls P0 j w).1 ≤ dd P v w := by
    intro v w hv hw
    unfold cls; rw [dif_pos hv, dif_pos hw]
    exact classRes_le P (mem_commClass.2 ⟨reaches_refl _ _, reaches_refl _ _⟩)
      (mem_commClass.2 ⟨reaches_refl _ _, reaches_refl _ _⟩)
  have hsurj : ∀ i : RecClass P0, ∃ v, IsRecurrentState P0 v ∧ cls P0 j v = i := by
    intro i
    have hi := i.2
    unfold recurrentClasses at hi
    obtain ⟨r, hr, hri⟩ := Finset.mem_image.1 hi
    have hr : IsRecurrentState P0 r := (Finset.mem_filter.1 hr).2
    refine ⟨r, hr, ?_⟩
    unfold cls; rw [dif_pos hr]; exact Subtype.ext hri
  obtain ⟨σ, hσ, hσc⟩ := contract (IsRecurrentState P0) (dd P) x j (cls P0 j)
    (fun i k => classResistance P i.1 k.1) hxrec hclsx (fun _ _ => classRes_nonneg _ _ _)
    hRd hsurj (dd_nonneg P) (dd_tri P) τ hτ hτg
  calc classPotential P0 P j ≤ ∑ i ∈ univ.erase j, classResistance P i.1 (σ i).1 :=
        iInf₂_le σ hσ
    _ ≤ ∑ v ∈ univ.erase x, dd P v (τ v) := hσc
    _ ≤ ∑ v ∈ univ.erase x, dd P v (T v) := hτc
    _ ≤ ∑ v ∈ univ.erase x, ((resistance P v (T v) : ℝ) : EReal) :=
        sum_le_sum fun v hv => dd_edge P (hT.2 v (ne_of_mem_erase hv))
    _ = _ := (coe_sum _ _).symm

end Young

end YC2Aux

open YoungConventions.Perturbed in
theorem solution {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (P0 : Matrix X X ℝ) (hP0 : P0 ∈ Matrix.rowStochastic ℝ X)
    (P : ℝ → Matrix X X ℝ) (a : ℝ) (hP : IsRegularPerturbation P0 P a)
    (j : RecClass P0) (x : X) (hx : x ∈ j.1) :
    statePotential P x = classPotential P0 P j :=
  le_antisymm (YC2Aux.le_dir hP0 hP j x hx) (YC2Aux.ge_dir hP0 hP j x hx)
