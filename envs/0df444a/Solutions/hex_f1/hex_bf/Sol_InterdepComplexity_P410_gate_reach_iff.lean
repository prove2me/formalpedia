-- Prove2me | solution 1 for InterdepComplexity.P410.gate_reach_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:07:32.931195+00:00
-- url     : https://prove2.me/submissions/d85714bb-6faf-4bc3-9153-d56365de4ba3

import Mathlib
import Definitions.hex_bc.hex_97.Def_InterdepComplexity_P410_GateGraph

set_option autoImplicit false

/-! # Chains of gate vertices over a sorted list (one half of the graph `DG(v)`)

`P` lists the vertices sorted by the key `grp x + val x` with `0 < val < 1`; so it is sorted by
group, and inside a group by `val`. Gate `j` points to `P[j]` and to gate `j+1` (same group). A
vertex at position `j` points to gate `gnext j`, the first later position of its group with a
strictly larger `val`. -/

namespace InterdepComplexity.P410

variable {P grp val}

theorem Chain.key_le (hc : Chain P grp val) {i j : ℕ} (hij : i ≤ j) (hj : j < P.length) :
    (grp P[i] : ℚ) + val (P[i]'(by omega)) ≤ grp P[j] + val P[j] := by
  rcases eq_or_lt_of_le hij with rfl | h
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hc.sorted i j (by omega) hj h

theorem Chain.grp_le (hc : Chain P grp val) {i j : ℕ} (hij : i ≤ j) (hj : j < P.length) :
    grp (P[i]'(by omega)) ≤ grp P[j] := by
  have h1 := hc.key_le hij hj
  have h2 := hc.pos _ (List.getElem_mem (l := P) (n := i) (by omega))
  have h3 := hc.lt1 _ (List.getElem_mem (l := P) (n := j) hj)
  have : (grp (P[i]'(by omega)) : ℚ) < grp P[j] + 1 := by linarith
  have : grp (P[i]'(by omega)) < grp P[j] + 1 := by exact_mod_cast this
  omega

theorem Chain.val_le (hc : Chain P grp val) {i j : ℕ} (hij : i ≤ j) (hj : j < P.length)
    (hg : grp (P[i]'(by omega)) = grp P[j]) : val (P[i]'(by omega)) ≤ val P[j] := by
  have h1 := hc.key_le hij hj
  rw [hg] at h1; linarith

theorem Chain.grp_mid (hc : Chain P grp val) {i m j : ℕ} (him : i ≤ m) (hmj : m ≤ j)
    (hj : j < P.length) (hg : grp (P[i]'(by omega)) = grp P[j]) :
    grp (P[m]'(by omega)) = grp (P[i]'(by omega)) := by
  have := hc.grp_le him (by omega)
  have := hc.grp_le hmj hj
  omega

theorem Chain.lt_of_val (hc : Chain P grp val) {i j : ℕ} (hi : i < P.length) (hj : j < P.length)
    (hg : grp P[i] = grp P[j]) (hv : val P[i] < val P[j]) : i < j := by
  by_contra h
  have := hc.val_le (i := j) (j := i) (by omega) hi hg.symm
  linarith

/-- Soundness of `gnext`. -/
theorem gnext_sound (hc : Chain P grp val) (j q : ℕ) (h : gnext P grp val j = some q) :
    ∃ (hj : j < P.length) (hq : q < P.length), j < q ∧ grp P[q] = grp P[j] ∧ val P[j] < val P[q] ∧
      ∀ m (hm : m < P.length), j ≤ m → m < q → grp P[m] = grp P[j] := by
  induction' hn : P.length - j using Nat.strong_induction_on with n ih generalizing j
  rw [gnext] at h
  split_ifs at h with h1 h2 h3
  · cases h
    refine ⟨by omega, h1, by omega, h2, h3, fun m hm hjm hmq => ?_⟩
    have : m = j := by omega
    subst this; rfl
  · obtain ⟨hj1, hq, hjq, hg, hv, hmid⟩ := ih (P.length - (j + 1)) (by omega) (j + 1) h rfl
    refine ⟨by omega, hq, by omega, by rw [hg, h2], ?_, fun m hm hjm hmq => ?_⟩
    · have := hc.val_le (i := j) (j := j + 1) (by omega) h1 h2.symm
      exact lt_of_le_of_lt this hv
    · rcases eq_or_lt_of_le hjm with rfl | hlt
      · rfl
      · rw [hmid m hm (by omega) hmq, h2]

/-- `gnext` finds a position no later than any strictly larger member of the group. -/
theorem gnext_complete (hc : Chain P grp val) (j m : ℕ) (hj : j < m) (hm : m < P.length)
    (hg : grp P[m] = grp P[j]) (hv : val P[j] < val P[m]) :
    ∃ q, gnext P grp val j = some q ∧ q ≤ m := by
  induction' hn : m - j using Nat.strong_induction_on with n ih generalizing j
  rw [gnext]
  have h1 : j + 1 < P.length := by omega
  have hg1 : grp P[j + 1] = grp P[j] := by
    have := hc.grp_mid (i := j) (m := j + 1) (j := m) (by omega) (by omega) hm hg.symm
    exact this
  rw [dif_pos h1, if_pos hg1]
  split_ifs with h3
  · exact ⟨j + 1, rfl, by omega⟩
  · have hjm : j + 1 < m := by
      rcases eq_or_lt_of_le (show j + 1 ≤ m by omega) with e | e
      · subst e; exact absurd hv h3
      · exact e
    exact ih (m - (j + 1)) (by omega) (j + 1) hjm (by rw [hg, hg1]) (by
      have := not_lt.mp h3; exact lt_of_le_of_lt this hv) rfl


section half
variable {P : List ℤ} {grp : ℤ → ℤ} {val : ℤ → ℚ}

/-- A gate `j` is good if some earlier member of its group with a strictly smaller value is
already reached (`R`). -/
def GoodG (P : List ℤ) (grp : ℤ → ℤ) (val : ℤ → ℚ) (R : ℕ → Prop) (j : ℕ) : Prop :=
  ∃ (hj : j < P.length) (i : ℕ) (hi : i < j), R (P[i]'(by omega)).toNat ∧
    grp (P[i]'(by omega)) = grp P[j] ∧ val (P[i]'(by omega)) < val P[j]

theorem GoodG.elem {R : ℕ → Prop} (hR : ∀ a b (ha : a < P.length) (hb : b < P.length),
    R P[a].toNat → grp P[a] = grp P[b] → val P[a] < val P[b] → R P[b].toNat) {j : ℕ}
    (h : GoodG P grp val R j) : ∃ hj : j < P.length, R P[j].toNat := by
  obtain ⟨hj, i, hi, h1, h2, h3⟩ := h
  exact ⟨hj, hR i j _ hj h1 h2 h3⟩

theorem GoodG.next (hc : Chain P grp val) {R : ℕ → Prop} {j : ℕ} (h : GoodG P grp val R j)
    (h1 : j + 1 < P.length) (hg : grp P[j+1] = grp (P[j]'(by omega))) :
    GoodG P grp val R (j+1) := by
  obtain ⟨hj, i, hi, hR, h2, h3⟩ := h
  refine ⟨h1, i, by omega, hR, by rw [h2, hg], ?_⟩
  exact lt_of_lt_of_le h3 (hc.val_le (by omega) h1 hg.symm)

theorem GoodG.ofNext (hc : Chain P grp val) {R : ℕ → Prop} {i q : ℕ} (hi : i < P.length)
    (hR : R P[i].toNat) (h : gnext P grp val i = some q) : GoodG P grp val R q := by
  obtain ⟨_, hq, hiq, hg, hv, -⟩ := gnext_sound hc i q h
  exact ⟨hq, i, hiq, hR, hg.symm, hv⟩

end half

namespace GS

variable {g : GS}

/-- The invariant of the forward direction. -/
def Good (g : GS) (R : ℕ → Prop) (u : ℕ) : Prop :=
  if u < g.N then R u
  else if u < 2 * g.N then GoodG g.PR g.gR g.vR R (u - g.N)
  else GoodG g.PC g.gC g.vC R (u - 2 * g.N)

theorem toNat_get (hok : g.Ok) {P : List ℤ} (hP : P = g.PR ∨ P = g.PC) (i : ℕ) (hi : i < P.length) :
    ((P[i].toNat : ℕ) : ℤ) = P[i] ∧ P[i].toNat < g.N := by
  have := (show 0 ≤ P[i] ∧ P[i] < g.N by
    rcases hP with rfl | rfl
    · exact hok.rngR _ (List.getElem_mem hi)
    · exact hok.rngC _ (List.getElem_mem hi))
  omega

theorem good_step (hok : g.Ok) {R : ℕ → Prop} (hR : ∀ a b, R a → g.arcI a b → R b) {u w : ℕ}
    (hu : g.Good R u) (he : g.E u w) : g.Good R w := by
  have hRR : ∀ a b (ha : a < g.PR.length) (hb : b < g.PR.length),
      R g.PR[a].toNat → g.gR g.PR[a] = g.gR g.PR[b] → g.vR g.PR[a] < g.vR g.PR[b] →
      R g.PR[b].toNat := by
    intro a b ha hb h1 h2 h3
    obtain ⟨ea, la⟩ := toNat_get hok (Or.inl rfl) a ha
    obtain ⟨eb, lb⟩ := toNat_get hok (Or.inl rfl) b hb
    exact hR _ _ h1 ⟨la, lb, Or.inl ⟨by rw [ea, eb, h2], by rw [ea, eb]; exact h3⟩⟩
  have hRC : ∀ a b (ha : a < g.PC.length) (hb : b < g.PC.length),
      R g.PC[a].toNat → g.gC g.PC[a] = g.gC g.PC[b] → g.vC g.PC[a] < g.vC g.PC[b] →
      R g.PC[b].toNat := by
    intro a b ha hb h1 h2 h3
    obtain ⟨ea, la⟩ := toNat_get hok (Or.inr rfl) a ha
    obtain ⟨eb, lb⟩ := toNat_get hok (Or.inr rfl) b hb
    exact hR _ _ h1 ⟨la, lb, Or.inr ⟨by rw [ea, eb, h2], by rw [ea, eb]; exact h3⟩⟩
  have lR := hok.lR
  have lC := hok.lC
  unfold Good at hu
  rcases he with he | he
  · -- first slot
    unfold SA at he
    split_ifs at hu he with h1 h2 h3
    · -- real vertex: row gate
      have hm := hok.memR u h1
      have hi := List.idxOf_lt_length_of_mem hm
      have hgi := List.getElem_idxOf hi
      cases hq : gnext g.PR g.gR g.vR (g.PR.idxOf (u : ℤ)) with
      | none => rw [hq] at he; simp [gate] at he
      | some q =>
        rw [hq] at he; simp only [gate] at he
        have hw : w = g.N + q := by omega
        obtain ⟨_, hql, -⟩ := gnext_sound hok.chR _ q hq
        have hG := GoodG.ofNext (R := R) hok.chR hi (by rw [hgi]; simpa using hu) hq
        unfold Good; rw [if_neg (by omega), if_pos (by omega)]
        rw [show w - g.N = q by omega]; exact hG
    · -- row gate: its element
      obtain ⟨hj, hRj⟩ := hu.elem hRR
      rw [List.getD_eq_getElem _ _ hj] at he
      obtain ⟨e1, l1⟩ := toNat_get hok (Or.inl rfl) _ hj
      have : w = g.PR[u - g.N].toNat := by omega
      unfold Good; rw [if_pos (by omega)]; rw [this]; exact hRj
    · -- column gate: its element
      obtain ⟨hj, hRj⟩ := hu.elem hRC
      rw [List.getD_eq_getElem _ _ hj] at he
      obtain ⟨e1, l1⟩ := toNat_get hok (Or.inr rfl) _ hj
      have : w = g.PC[u - 2 * g.N].toNat := by omega
      unfold Good; rw [if_pos (by omega)]; rw [this]; exact hRj
  · unfold SB at he
    split_ifs at hu he with h1 h2 h3
    · -- real vertex: column gate
      have hm := hok.memC u h1
      have hi := List.idxOf_lt_length_of_mem hm
      have hgi := List.getElem_idxOf hi
      cases hq : gnext g.PC g.gC g.vC (g.PC.idxOf (u : ℤ)) with
      | none => rw [hq] at he; simp [gate] at he
      | some q =>
        rw [hq] at he; simp only [gate] at he
        have hw : w = 2 * g.N + q := by omega
        obtain ⟨_, hql, -⟩ := gnext_sound hok.chC _ q hq
        have hG := GoodG.ofNext (R := R) hok.chC hi (by rw [hgi]; simpa using hu) hq
        unfold Good; rw [if_neg (by omega), if_neg (by omega)]
        rw [show w - 2 * g.N = q by omega]; exact hG
    · -- row gate: next gate
      unfold chainNext at he
      split_ifs at he with hc
      · obtain ⟨hc1, hc2⟩ := hc
        have hw : w = g.N + (u - g.N) + 1 := by omega
        rw [List.getD_eq_getElem _ _ hc1, List.getD_eq_getElem _ _ (by omega)] at hc2
        have := hu.next hok.chR hc1 hc2
        unfold Good; rw [if_neg (by omega), if_pos (by omega)]
        rw [show w - g.N = u - g.N + 1 by omega]; exact this
    · unfold chainNext at he
      split_ifs at he with hc
      · obtain ⟨hc1, hc2⟩ := hc
        have hw : w = 2 * g.N + (u - 2 * g.N) + 1 := by omega
        rw [List.getD_eq_getElem _ _ hc1, List.getD_eq_getElem _ _ (by omega)] at hc2
        have := hu.next hok.chC hc1 hc2
        unfold Good; rw [if_neg (by omega), if_neg (by omega)]
        rw [show w - 2 * g.N = u - 2 * g.N + 1 by omega]; exact this

/-- Forward direction: graph reachability between real vertices is constraint reachability. -/
theorem reach_fwd (hok : g.Ok) {x y : ℕ} (hx : x < g.N) (hy : y < g.N)
    (h : Relation.ReflTransGen g.E x y) : Relation.ReflTransGen g.arcI x y := by
  have hR : ∀ a b, Relation.ReflTransGen g.arcI x a → g.arcI a b →
      Relation.ReflTransGen g.arcI x b := fun a b h1 h2 => h1.tail h2
  have : g.Good (Relation.ReflTransGen g.arcI x) y := by
    clear hy
    induction h with
    | refl => unfold Good; rw [if_pos hx]
    | tail _ he ih => exact good_step hok hR ih he
  unfold Good at this; rwa [if_pos hy] at this

theorem chainR (hok : g.Ok) {j m : ℕ} (hjm : j ≤ m) (hm : m < g.N)
    (hg : ∀ t (ht : t < g.PR.length), j ≤ t → t ≤ m →
      g.gR g.PR[t] = g.gR (g.PR[j]'(by have := hok.lR; omega))) :
    Relation.ReflTransGen g.E (g.N + j) (g.N + m) := by
  have lR := hok.lR
  induction m, hjm using Nat.le_induction with
  | base => exact Relation.ReflTransGen.refl
  | succ m hjm ih =>
    refine (ih (by omega) (fun t ht h1 h2 => hg t ht h1 (by omega))).tail ?_
    right
    unfold SB
    rw [if_neg (by omega), if_pos (by omega)]
    unfold chainNext
    simp only [show g.N + m - g.N = m by omega]
    rw [if_pos]
    · push_cast; ring
    · refine ⟨by omega, ?_⟩
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
        hg (m+1) (by omega) (by omega) le_rfl, hg m (by omega) hjm (by omega)]

theorem chainC (hok : g.Ok) {j m : ℕ} (hjm : j ≤ m) (hm : m < g.N)
    (hg : ∀ t (ht : t < g.PC.length), j ≤ t → t ≤ m →
      g.gC g.PC[t] = g.gC (g.PC[j]'(by have := hok.lC; omega))) :
    Relation.ReflTransGen g.E (2 * g.N + j) (2 * g.N + m) := by
  have lC := hok.lC
  induction m, hjm using Nat.le_induction with
  | base => exact Relation.ReflTransGen.refl
  | succ m hjm ih =>
    refine (ih (by omega) (fun t ht h1 h2 => hg t ht h1 (by omega))).tail ?_
    right
    unfold SB
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    unfold chainNext
    simp only [show 2 * g.N + m - 2 * g.N = m by omega]
    rw [if_pos]
    · push_cast; ring
    · refine ⟨by omega, ?_⟩
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
        hg (m+1) (by omega) (by omega) le_rfl, hg m (by omega) hjm (by omega)]

theorem arc_reach (hok : g.Ok) {a b : ℕ} (h : g.arcI a b) : Relation.ReflTransGen g.E a b := by
  obtain ⟨ha, hb, h | h⟩ := h
  · have lR := hok.lR
    have hia := List.idxOf_lt_length_of_mem (hok.memR a ha)
    have hib := List.idxOf_lt_length_of_mem (hok.memR b hb)
    have ga := List.getElem_idxOf hia
    have gb := List.getElem_idxOf hib
    set i := g.PR.idxOf (a : ℤ)
    set m := g.PR.idxOf (b : ℤ)
    have hg : g.gR g.PR[m] = g.gR g.PR[i] := by rw [ga, gb, h.1]
    have hv : g.vR g.PR[i] < g.vR g.PR[m] := by rw [ga, gb]; exact h.2
    have him := hok.chR.lt_of_val hia hib hg.symm hv
    obtain ⟨q, hq, hqm⟩ := gnext_complete hok.chR i m him hib hg hv
    obtain ⟨-, hql, hiq, -, -, -⟩ := gnext_sound hok.chR i q hq
    have e1 : g.E a (g.N + q) := by
      left; unfold SA; rw [if_pos ha, hq]; simp [gate]
    have e2 : Relation.ReflTransGen g.E (g.N + q) (g.N + m) :=
      chainR hok hqm (by omega) (fun t ht h1 h2 => by
        rw [hok.chR.grp_mid (i := i) (m := t) (j := m) (by omega) h2 hib hg.symm,
          hok.chR.grp_mid (i := i) (m := q) (j := m) (by omega) hqm hib hg.symm])
    have e3 : g.E (g.N + m) b := by
      left; unfold SA; rw [if_neg (by omega), if_pos (by omega),
        show g.N + m - g.N = m by omega, List.getD_eq_getElem _ _ hib, gb]
    exact (Relation.ReflTransGen.single e1).trans (e2.tail e3)
  · have lC := hok.lC
    have hia := List.idxOf_lt_length_of_mem (hok.memC a ha)
    have hib := List.idxOf_lt_length_of_mem (hok.memC b hb)
    have ga := List.getElem_idxOf hia
    have gb := List.getElem_idxOf hib
    set i := g.PC.idxOf (a : ℤ)
    set m := g.PC.idxOf (b : ℤ)
    have hg : g.gC g.PC[m] = g.gC g.PC[i] := by rw [ga, gb, h.1]
    have hv : g.vC g.PC[i] < g.vC g.PC[m] := by rw [ga, gb]; exact h.2
    have him := hok.chC.lt_of_val hia hib hg.symm hv
    obtain ⟨q, hq, hqm⟩ := gnext_complete hok.chC i m him hib hg hv
    obtain ⟨-, hql, hiq, -, -, -⟩ := gnext_sound hok.chC i q hq
    have e1 : g.E a (2 * g.N + q) := by
      right; unfold SB; rw [if_pos ha, hq]; simp [gate]
    have e2 : Relation.ReflTransGen g.E (2 * g.N + q) (2 * g.N + m) :=
      chainC hok hqm (by omega) (fun t ht h1 h2 => by
        rw [hok.chC.grp_mid (i := i) (m := t) (j := m) (by omega) h2 hib hg.symm,
          hok.chC.grp_mid (i := i) (m := q) (j := m) (by omega) hqm hib hg.symm])
    have e3 : g.E (2 * g.N + m) b := by
      left; unfold SA; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show 2 * g.N + m - 2 * g.N = m by omega, List.getD_eq_getElem _ _ hib, gb]
    exact (Relation.ReflTransGen.single e1).trans (e2.tail e3)

/-- **Gate-graph reachability.** Between real vertices, reachability in the gate graph equals
reachability in the constraint graph. -/
theorem reach_iff (hok : g.Ok) {x y : ℕ} (hx : x < g.N) (hy : y < g.N) :
    Relation.ReflTransGen g.E x y ↔ Relation.ReflTransGen g.arcI x y := by
  refine ⟨reach_fwd hok hx hy, fun h => ?_⟩
  clear hy
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact ih.trans (arc_reach hok hab)

end GS

end InterdepComplexity.P410

open InterdepComplexity.P410 in
theorem solution (g : GS) (hok : g.Ok) {x y : ℕ} (hx : x < g.N) (hy : y < g.N) :
    Relation.ReflTransGen g.E x y ↔ Relation.ReflTransGen g.arcI x y :=
  GS.reach_iff hok hx hy
