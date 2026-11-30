-- Prove2me | solution 1 for RobertsonSeymour1986.GM5.balanced_separation_of_set
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:45:03.953059+00:00
-- url     : https://prove2.me/submissions/667ed785-9cf4-4903-958f-c3564d50e025

import Mathlib
import Definitions.hex_7f.hex_53.Def_RobertsonSeymour1986_GM5_NoGridMinor
import Definitions.hex_37.hex_6a.Def_RobertsonSeymour1986_GM5_Params
import Definitions.hex_02.hex_ea.Def_RobertsonSeymour1986_GM5_IsSeparation
import Definitions.hex_da.hex_af.Def_RobertsonSeymour1986_GM5_ExGrid_Defs
import Theorems.hex_a2.hex_63.Thm_RobertsonSeymour1986_GM5_ExGrid_grid_minor_of_haven

open RobertsonSeymour1986.GM5 RobertsonSeymour1986.GM5.ExGrid

namespace GM5_BS72_k

lemma alpha_pos (θ : ℕ) (k n : ℕ) : 1 ≤ alpha θ k n := by
  match k with
  | 0 => simp [alpha]
  | 1 => simp [alpha]
  | 2 => simp [alpha]
  | k + 3 =>
    rw [alpha]
    exact le_add_right Nat.one_le_two_pow

lemma le_two_pow_pred (n : ℕ) (hn : 1 ≤ n) : n ≤ 2 ^ (n - 1) := by
  have := Nat.lt_two_pow_self (n := n - 1)
  omega

lemma phiAux_mono (θ : ℕ) (_hθ : 2 ≤ θ ^ 2 / 2) : ∀ j, phiAux θ j ≤ phiAux θ (j + 1) := by
  intro j
  rw [phiAux]
  exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

lemma phiAux_mono' (θ : ℕ) (hθ : 2 ≤ θ ^ 2 / 2) (i j : ℕ) (h : i ≤ j) :
    phiAux θ i ≤ phiAux θ j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; rfl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · exact (ih (by omega)).trans (phiAux_mono θ hθ j)
    · have : i = j + 1 := by omega
      subst this; rfl

/-- lower bound: θ₂ ≥ 2^P with P = (θ²/2)θ² -/
lemma theta2_ge (θ : ℕ) (hθ : 2 ≤ θ ^ 2 / 2) :
    2 ^ ((θ ^ 2 / 2) * θ ^ 2) ≤ theta2 θ := by
  have h1 : 2 ≤ theta1 θ := by
    unfold theta1; have := alpha_pos θ (θ ^ 2 / 2) (θ ^ 2 / 2); omega
  have hφ : phiAux θ 1 ≤ phi θ 0 := by
    unfold phi; exact phiAux_mono' θ hθ 1 _ (by omega)
  have hp1 : 2 ^ ((θ ^ 2 / 2) * θ ^ 2) ≤ phiAux θ 1 := by
    simp only [phiAux]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have : phi θ 0 ≤ theta2 θ := by unfold theta2; omega
  omega

lemma upper (r : ℕ) (hr : 6 ≤ r) : Kbig r ≤ 2 ^ (4 * r ^ 7) := by
  have hrx : r ≤ 2 ^ r := (Nat.lt_two_pow_self).le
  have hrr : r ^ r ≤ 2 ^ (r * r) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hrx r
  have hN : Nrows r ≤ 2 ^ (r * r + 1) := by
    unfold Nrows; rw [pow_succ]; have := Nat.one_le_two_pow (n := r * r); omega
  have hNr : Nrows r ^ r ≤ 2 ^ ((r * r + 1) * r) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hN r
  have hr2 : r ^ 2 ≤ 2 ^ (2 * r) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left hrx 2
  have hD : Dcols r ≤ 2 ^ (2 * r + (r * r + 1) * r) := by
    unfold Dcols; rw [pow_add]; exact Nat.mul_le_mul hr2 hNr
  have hD2 : Dcols r ^ 2 ≤ 2 ^ (2 * (2 * r + (r * r + 1) * r)) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left hD 2
  have hc : cfac r ≤ 2 ^ (r * r + 4) := by
    unfold cfac
    have : 2 ^ (r * r + 4) = 8 * 2 ^ (r * r + 1) := by
      rw [show r * r + 4 = (r * r + 1) + 3 by ring, pow_add]; ring
    have := Nat.one_le_two_pow (n := r * r + 1)
    omega
  have hM : r * r * (r * r) ≤ 2 ^ (4 * r) := by
    have : r * r * (r * r) = r ^ 4 := by ring
    rw [this, pow_mul']; exact Nat.pow_le_pow_left hrx 4
  set E := 2 + 4 * r + 2 * (2 * r + (r * r + 1) * r) + (r * r + 4) with hE
  have hbase : 2 * (r * r * (r * r)) * Dcols r ^ 2 * cfac r + 1 ≤ 2 ^ E := by
    have hprod : 2 * (r * r * (r * r)) * Dcols r ^ 2 * cfac r ≤
        2 ^ (1 + 4 * r + 2 * (2 * r + (r * r + 1) * r) + (r * r + 4)) := by
      rw [pow_add, pow_add, pow_add, pow_one]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hM) hD2) hc
    have : 2 ^ E = 2 * 2 ^ (1 + 4 * r + 2 * (2 * r + (r * r + 1) * r) + (r * r + 4)) := by
      rw [hE, ← pow_succ']; congr 1; ring
    have hpos : 1 ≤ 2 ^ (1 + 4 * r + 2 * (2 * r + (r * r + 1) * r) + (r * r + 4)) :=
      Nat.one_le_two_pow
    omega
  have hpow : Kdem r (r * r * (r * r)) ≤ 2 ^ (E * (r * r * (r * r))) := by
    unfold Kdem
    calc _ ≤ (2 ^ E) ^ (r * r * (r * r)) := Nat.pow_le_pow_left hbase _
      _ = _ := (pow_mul _ _ _).symm
  have hEle : E ≤ 3 * r ^ 3 := by
    rw [hE]; nlinarith [hr]
  have hsq : r * r + 1 ≤ 2 ^ (2 * r) := by
    have h36 : 36 ≤ r * r := by nlinarith
    have : r * r < 2 ^ (2 * r) := by
      calc r * r = r ^ 2 := by ring
        _ < (2 ^ r) ^ 2 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)
        _ = 2 ^ (2 * r) := by rw [← pow_mul, mul_comm]
    omega
  have hexp : 2 * r + E * (r * r * (r * r)) ≤ 4 * r ^ 7 := by
    have h1 : E * (r * r * (r * r)) ≤ 3 * r ^ 3 * (r * r * (r * r)) :=
      Nat.mul_le_mul_right _ hEle
    have h2 : 2 * r ≤ r ^ 7 := by
      have : r ≤ r ^ 7 := Nat.le_self_pow (by norm_num) r
      have : 2 * r ≤ r * r := Nat.mul_le_mul_right r (by omega)
      have : r * r ≤ r ^ 7 := by
        calc r * r = r ^ 2 := by ring
          _ ≤ r ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have h3 : 3 * r ^ 3 * (r * r * (r * r)) = 3 * r ^ 7 := by ring
    omega
  unfold Kbig
  calc (r * r + 1) * Kdem r (r * r * (r * r))
      ≤ 2 ^ (2 * r) * 2 ^ (E * (r * r * (r * r))) := Nat.mul_le_mul hsq hpow
    _ = 2 ^ (2 * r + E * (r * r * (r * r))) := by rw [pow_add]
    _ ≤ 2 ^ (4 * r ^ 7) := Nat.pow_le_pow_right (by norm_num) hexp


lemma theta7_ge (θ : ℕ) (h6 : 6 ≤ θ) : 2 ^ (4 * θ ^ 7) ≤ theta7 θ ∧ 3 ≤ theta8 θ := by
  have hsq : 36 ≤ θ ^ 2 := by nlinarith
  have hh : 18 ≤ θ ^ 2 / 2 := by omega
  have hh2 : 2 ≤ θ ^ 2 / 2 := by omega
  set P := (θ ^ 2 / 2) * θ ^ 2 with hP
  have hP7 : 7 * θ + 2 ≤ P := by
    have : 18 * θ ^ 2 ≤ P := Nat.mul_le_mul_right _ hh
    nlinarith
  have h2 : 2 ^ P ≤ theta2 θ := theta2_ge θ hh2
  have hPlt : P < 2 ^ P := Nat.lt_two_pow_self
  have h32 : theta2 θ ≤ theta3 θ := by
    unfold theta3
    have hθ2 : 1 ≤ theta2 θ := le_trans Nat.one_le_two_pow h2
    calc theta2 θ ≤ 2 ^ (theta2 θ - 1) := le_two_pow_pred _ hθ2
      _ ≤ (θ ^ 2 / 2) ^ (theta2 θ - 1) := Nat.pow_le_pow_left hh2 _
  have h4 : theta2 θ ≤ theta4 θ := by
    unfold theta4
    have := Nat.choose_pos h32
    have : theta2 θ ≤ theta2 θ * Nat.choose (theta3 θ) (theta2 θ) :=
      Nat.le_mul_of_pos_right _ this
    omega
  have h45 : theta4 θ ≤ theta5 θ := by
    unfold theta5
    have hθ4 : 1 ≤ theta4 θ := le_trans (le_trans Nat.one_le_two_pow h2) h4
    calc theta4 θ ≤ 2 ^ (theta4 θ - 1) := le_two_pow_pred _ hθ4
      _ ≤ (θ ^ 2 / 2) ^ (theta4 θ - 1) := Nat.pow_le_pow_left hh2 _
  have h5 : 2 ^ P ≤ theta5 θ := by
    unfold theta5
    calc 2 ^ P ≤ 2 ^ (theta4 θ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ (θ ^ 2 / 2) ^ (theta4 θ - 1) := Nat.pow_le_pow_left hh2 _
  have h57 : 4 * θ ^ 7 ≤ 2 ^ P := by
    have hx : θ ^ 7 ≤ (2 ^ θ) ^ 7 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 7
    have : 2 ^ (7 * θ + 2) = 4 * (2 ^ θ) ^ 7 := by
      rw [pow_add, mul_comm 7 θ, pow_mul]; ring
    have : 2 ^ (7 * θ + 2) ≤ 2 ^ P := Nat.pow_le_pow_right (by norm_num) hP7
    omega
  have h6' : theta3 θ ≤ theta6 θ := by
    unfold theta6
    have := Nat.choose_pos h45
    have : theta3 θ ≤ theta3 θ * Nat.choose (theta5 θ) (theta4 θ) :=
      Nat.le_mul_of_pos_right _ this
    omega
  have hθ3 : θ ^ 3 ≤ θ ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h6big : 4 * θ ^ 3 ≤ theta6 θ := by omega
  have hexp : 4 * θ ^ 7 ≤ theta6 θ * θ ^ 4 := by
    have : 4 * θ ^ 3 * θ ^ 4 ≤ theta6 θ * θ ^ 4 := Nat.mul_le_mul_right _ h6big
    have e : 4 * θ ^ 3 * θ ^ 4 = 4 * θ ^ 7 := by ring
    omega
  have h5ge3 : 3 ≤ theta5 θ := by
    have : 4 ≤ 4 * θ ^ 7 := by have := Nat.one_le_pow 7 θ (by omega); omega
    omega
  refine ⟨?_, ?_⟩
  · unfold theta7
    obtain ⟨m, hm⟩ : ∃ m, theta5 θ = m + 3 := ⟨theta5 θ - 3, by omega⟩
    rw [hm, alpha]
    calc 2 ^ (4 * θ ^ 7) ≤ 2 ^ (theta6 θ * θ ^ 4) := Nat.pow_le_pow_right (by norm_num) hexp
      _ ≤ _ := Nat.le_add_right _ _
  · unfold theta8
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h3 : 9 ≤ 3 ^ theta5 θ := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ theta5 θ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 9 ≤ 3 * theta5 θ := by omega
    have : 8 ≤ 3 ^ theta5 θ - 1 := by omega
    nlinarith

end GM5_BS72_k

namespace GM5_BS72

set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- walk-connected finset -/
def CS (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ S

lemma lift_reach (S : Set V) : ∀ {x y : V} (p : G.Walk x y) (h : ∀ z ∈ p.support, z ∈ S),
    (G.induce S).Reachable ⟨x, h x p.start_mem_support⟩ ⟨y, h y p.end_mem_support⟩
  | _, _, .nil, _ => SimpleGraph.Reachable.refl _
  | _, _, .cons hadj q, h => by
    have h1 : ∀ z ∈ q.support, z ∈ S := fun z hz => h z (by simp [hz])
    refine SimpleGraph.Reachable.trans ?_ (lift_reach S q h1)
    exact SimpleGraph.Adj.reachable (by simpa using hadj)

lemma map_walk (S : Set V) {a b : S} (p : (G.induce S).Walk a b) :
    ∃ q : G.Walk a.1 b.1, ∀ z ∈ q.support, z ∈ S := by
  induction p with
  | @nil u => exact ⟨.nil, fun z hz => by simp at hz; subst hz; exact u.2⟩
  | @cons u v w hadj q ih =>
    obtain ⟨q', hq'⟩ := ih
    refine ⟨.cons (by simpa using hadj) q', ?_⟩
    intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact u.2
    · exact hq' z hz

lemma map_walk_eq (S : Set V) {a b : S} (p : (G.induce S).Walk a b) :
    ∃ q : G.Walk a.1 b.1, q.support = p.support.map Subtype.val := by
  induction p with
  | @nil u => exact ⟨.nil, by simp⟩
  | @cons u v w hadj q ih =>
    obtain ⟨q', hq'⟩ := ih
    exact ⟨.cons (by simpa using hadj) q', by simp [hq']⟩

lemma cs_iff (S : Finset V) : CS G S ↔ (G.induce (S : Set V)).Connected := by
  constructor
  · rintro ⟨⟨x0, hx0⟩, h⟩
    haveI : Nonempty (S : Set V) := ⟨⟨x0, hx0⟩⟩
    refine SimpleGraph.Connected.mk ?_
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨p, hp⟩ := h x hx y hy
    exact lift_reach G _ p hp
  · intro hc
    obtain ⟨⟨x0, hx0⟩⟩ := hc.nonempty
    refine ⟨⟨x0, hx0⟩, ?_⟩
    intro x hx y hy
    obtain ⟨p⟩ := hc.preconnected ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨q, hq⟩ := map_walk G _ p
    exact ⟨q, fun z hz => by simpa using hq z hz⟩

lemma cs_union {A B : Finset V} (hA : CS G A) (hB : CS G B)
    (hab : ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) : CS G (A ∪ B) := by
  obtain ⟨a, ha, b, hb, hadj⟩ := hab
  refine ⟨hA.1.mono Finset.subset_union_left, ?_⟩
  have key : ∀ x ∈ A ∪ B, ∃ p : G.Walk x a, ∀ z ∈ p.support, z ∈ A ∪ B := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨p, hp⟩ := hA.2 x hx a ha
      exact ⟨p, fun z hz => Finset.mem_union_left _ (hp z hz)⟩
    · obtain ⟨p, hp⟩ := hB.2 x hx b hb
      refine ⟨p.append (SimpleGraph.Walk.cons hadj.symm .nil), ?_⟩
      intro z hz
      rw [SimpleGraph.Walk.mem_support_append_iff] at hz
      rcases hz with hz | hz
      · exact Finset.mem_union_right _ (hp z hz)
      · simp at hz; rcases hz with rfl | rfl
        · exact Finset.mem_union_right _ hb
        · exact Finset.mem_union_left _ ha
  intro x hx y hy
  obtain ⟨p, hp⟩ := key x hx
  obtain ⟨q, hq⟩ := key y hy
  refine ⟨p.append q.reverse, ?_⟩
  intro z hz
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse] at hz
  rcases hz with hz | hz
  · exact hp z hz
  · exact hq z hz

lemma cs_star (core : Finset V) (hcore : CS G core) (F : Finset (Finset V))
    (hF : ∀ K ∈ F, CS G K ∧ ∃ a ∈ K, ∃ b ∈ core, G.Adj a b) :
    CS G (core ∪ F.biUnion id) := by
  induction F using Finset.induction_on with
  | empty => simpa using hcore
  | insert K F hK ih =>
    have ih' := ih (fun K' hK' => hF K' (Finset.mem_insert_of_mem hK'))
    obtain ⟨hKc, a, ha, b, hb, hab⟩ := hF K (Finset.mem_insert_self _ _)
    have : core ∪ (insert K F).biUnion id = (core ∪ F.biUnion id) ∪ K := by
      ext x; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert, id]
      constructor
      · rintro (h | ⟨K', h1 | h1, h2⟩)
        · exact Or.inl (Or.inl h)
        · subst h1; exact Or.inr h2
        · exact Or.inl (Or.inr ⟨K', h1, h2⟩)
      · rintro ((h | ⟨K', h1, h2⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨K', Or.inr h1, h2⟩
        · exact Or.inr ⟨K, Or.inl rfl, h⟩
    rw [this]
    exact cs_union G ih' hKc ⟨b, Finset.mem_union_left _ hb, a, ha, hab.symm⟩

/-- exit lemma -/
lemma exit_edge (F : Finset V) : ∀ {x y : V} (p : G.Walk x y), x ∈ F → y ∉ F →
    ∃ a b, G.Adj a b ∧ a ∈ F ∧ b ∉ F ∧ a ∈ p.support ∧ b ∈ p.support
  | _, _, .nil, hx, hy => absurd hx hy
  | x, _, .cons (v := u) hadj q, hx, hy => by
    by_cases hu : u ∈ F
    · obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := exit_edge F q hu hy
      exact ⟨a, b, h1, h2, h3, by simp [h4], by simp [h5]⟩
    · exact ⟨x, u, hadj, hx, hu, by simp, by simp⟩

/-- a walk avoiding `Z` that starts in a closed set stays in it -/
lemma stay_in (Z F : Finset V) (hF : ∀ x ∈ F, ∀ y, G.Adj x y → y ∉ Z → y ∈ F) :
    ∀ {x y : V} (p : G.Walk x y), x ∈ F → (∀ z ∈ p.support, z ∉ Z) → ∀ z ∈ p.support, z ∈ F
  | _, _, .nil, hx, _ => by intro z hz; simp at hz; subst hz; exact hx
  | _, _, .cons hadj q, hx, hZ => by
    intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hx
    · exact stay_in Z F hF q (hF _ hx _ hadj (hZ _ (by simp))) (fun z hz => hZ z (by simp [hz])) z hz



section comp
open Classical

noncomputable def comp (Z : Finset V) (x : V) : Finset V :=
  Finset.univ.filter (fun y => ∃ p : G.Walk x y, ∀ u ∈ p.support, u ∉ Z)

lemma mem_comp {Z : Finset V} {x y : V} :
    y ∈ comp G Z x ↔ ∃ p : G.Walk x y, ∀ u ∈ p.support, u ∉ Z := by
  simp [comp]

lemma self_mem_comp {Z : Finset V} {x : V} (hx : x ∉ Z) : x ∈ comp G Z x :=
  (mem_comp G).2 ⟨.nil, by simpa using hx⟩

lemma not_mem_of_comp {Z : Finset V} {x y : V} (h : y ∈ comp G Z x) : y ∉ Z := by
  obtain ⟨p, hp⟩ := (mem_comp G).1 h
  exact hp y p.end_mem_support

lemma comp_closed {Z : Finset V} {x : V} : ∀ y ∈ comp G Z x, ∀ u, G.Adj y u → u ∉ Z →
    u ∈ comp G Z x := by
  intro y hy u hyu hu
  obtain ⟨p, hp⟩ := (mem_comp G).1 hy
  refine (mem_comp G).2 ⟨p.concat hyu, ?_⟩
  intro v hv
  rw [SimpleGraph.Walk.support_concat, List.mem_append,
    List.mem_singleton] at hv
  rcases hv with hv | rfl
  · exact hp v hv
  · exact hu

lemma comp_rel {Z : Finset V} {x y : V} (h : y ∈ comp G Z x) : x ∈ comp G Z y := by
  obtain ⟨p, hp⟩ := (mem_comp G).1 h
  exact (mem_comp G).2 ⟨p.reverse, by simpa using hp⟩

lemma comp_trans {Z : Finset V} {x y u : V} (h : y ∈ comp G Z x) (h2 : u ∈ comp G Z y) :
    u ∈ comp G Z x := by
  obtain ⟨p, hp⟩ := (mem_comp G).1 h
  obtain ⟨q, hq⟩ := (mem_comp G).1 h2
  refine (mem_comp G).2 ⟨p.append q, ?_⟩
  intro v hv
  rw [SimpleGraph.Walk.mem_support_append_iff] at hv
  rcases hv with hv | hv
  · exact hp v hv
  · exact hq v hv

lemma comp_eq {Z : Finset V} {x y : V} (h : y ∈ comp G Z x) : comp G Z y = comp G Z x := by
  ext u; constructor
  · intro hu; exact comp_trans G h hu
  · intro hu; exact comp_trans G (comp_rel G h) hu

lemma comp_disj {Z : Finset V} {x y : V} (h : comp G Z x ≠ comp G Z y) :
    Disjoint (comp G Z x) (comp G Z y) := by
  rw [Finset.disjoint_left]
  intro u hx hy
  exact h ((comp_eq G hx).symm.trans (comp_eq G hy))

lemma comp_cs {Z : Finset V} {x : V} (hx : x ∉ Z) : CS G (comp G Z x) := by
  refine ⟨⟨x, self_mem_comp G hx⟩, ?_⟩
  have key : ∀ y ∈ comp G Z x, ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ comp G Z x := by
    intro y hy
    obtain ⟨p, hp⟩ := (mem_comp G).1 hy
    exact ⟨p, stay_in G Z (comp G Z x) (comp_closed G) p (self_mem_comp G hx) hp⟩
  intro a ha b hb
  obtain ⟨p, hp⟩ := key a ha
  obtain ⟨q, hq⟩ := key b hb
  refine ⟨p.reverse.append q, ?_⟩
  intro z hz
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse] at hz
  rcases hz with hz | hz
  · exact hp z hz
  · exact hq z hz

lemma subset_comp {Z S : Finset V} (hS : CS G S) (hSZ : Disjoint S Z) {x : V} (hx : x ∈ S) :
    S ⊆ comp G Z x := by
  intro y hy
  obtain ⟨p, hp⟩ := hS.2 x hx y hy
  exact (mem_comp G).2 ⟨p, fun u hu => Finset.disjoint_left.1 hSZ (hp u hu)⟩

lemma comp_mono {Z Z' : Finset V} (h : Z ⊆ Z') {x : V} : comp G Z' x ⊆ comp G Z x := by
  intro y hy
  obtain ⟨p, hp⟩ := (mem_comp G).1 hy
  exact (mem_comp G).2 ⟨p, fun u hu hu' => hp u hu (h hu')⟩


lemma split_two {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) (T : ℕ)
    (hsum : ∑ i ∈ s, f i ≤ T) (hsmall : ∀ i ∈ s, 2 * f i ≤ T) :
    ∃ A ⊆ s, 3 * ∑ i ∈ A, f i ≤ 2 * T ∧ 3 * ∑ i ∈ s \ A, f i ≤ 2 * T := by
  classical
  set 𝒜 := s.powerset.filter (fun A => 3 * ∑ i ∈ A, f i ≤ 2 * T) with h𝒜
  have h0 : (∅ : Finset ι) ∈ 𝒜 := by simp [h𝒜]
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image 𝒜 (fun A => ∑ i ∈ A, f i) ⟨_, h0⟩
  rw [h𝒜, Finset.mem_filter, Finset.mem_powerset] at hA
  refine ⟨A, hA.1, hA.2, ?_⟩
  by_contra hbig
  push Not at hbig
  have hsplit : ∑ i ∈ s \ A, f i + ∑ i ∈ A, f i = ∑ i ∈ s, f i := Finset.sum_sdiff hA.1
  -- any i ∈ s \ A with f i > 0 has 3(∑A + f i) > 2T
  have key : ∀ i ∈ s \ A, 0 < f i → 2 * T < 3 * (∑ j ∈ A, f j + f i) := by
    intro i hi hpos
    by_contra hle
    push Not at hle
    have hmem : insert i A ∈ 𝒜 := by
      rw [h𝒜, Finset.mem_filter, Finset.mem_powerset]
      have hiA : i ∉ A := (Finset.mem_sdiff.1 hi).2
      refine ⟨Finset.insert_subset (Finset.mem_sdiff.1 hi).1 hA.1, ?_⟩
      rw [Finset.sum_insert hiA]; omega
    have := hmax _ hmem
    have hiA : i ∉ A := (Finset.mem_sdiff.1 hi).2
    rw [Finset.sum_insert hiA] at this
    omega
  obtain ⟨i, hi, hipos⟩ : ∃ i ∈ s \ A, 0 < f i := by
    by_contra h
    push Not at h
    have : ∑ i ∈ s \ A, f i = 0 := Finset.sum_eq_zero (fun i hi => by have := h i hi; omega)
    omega
  have hki := key i hi hipos
  have hsi := hsmall i (Finset.mem_sdiff.1 hi).1
  have hrest := Finset.sum_erase_add (s \ A) f hi
  obtain ⟨j, hj, hjpos⟩ : ∃ j ∈ (s \ A).erase i, 0 < f j := by
    by_contra h
    push Not at h
    have : ∑ j ∈ (s \ A).erase i, f j = 0 :=
      Finset.sum_eq_zero (fun j hj => by have := h j hj; omega)
    omega
  have hj' : j ∈ s \ A := Finset.mem_of_mem_erase hj
  have hkj := key j hj' hjpos
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  have hle2 : f i + f j ≤ ∑ k ∈ s \ A, f k := by
    rw [← hrest]
    have : f j ≤ ∑ k ∈ (s \ A).erase i, f k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
    omega
  omega

lemma heavy_or_sep (X W : Finset V) :
    (∃ x ∉ W, X.card < 2 * (comp G W x ∩ X).card) ∨
    ∃ V₁ V₂ : Finset V, IsSeparation G V₁ V₂ ∧ V₁ ∩ V₂ ⊆ W ∧
      3 * ((V₁ \ V₂) ∩ X).card ≤ 2 * X.card ∧ 3 * ((V₂ \ V₁) ∩ X).card ≤ 2 * X.card := by
  classical
  by_cases h : ∃ x ∉ W, X.card < 2 * (comp G W x ∩ X).card
  · exact Or.inl h
  right
  push Not at h
  set 𝒞 := (Finset.univ \ W).image (comp G W) with h𝒞
  have mem𝒞 : ∀ C ∈ 𝒞, ∃ c, c ∉ W ∧ C = comp G W c := by
    intro C hC
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hC
    exact ⟨c, (Finset.mem_sdiff.1 hc).2, rfl⟩
  have hdisj : ∀ C ∈ 𝒞, ∀ D ∈ 𝒞, C ≠ D → Disjoint C D := by
    intro C hC D hD hne
    obtain ⟨c, -, rfl⟩ := mem𝒞 C hC
    obtain ⟨d, -, rfl⟩ := mem𝒞 D hD
    exact comp_disj G hne
  have hsum : ∑ C ∈ 𝒞, (C ∩ X).card ≤ X.card := by
    rw [← Finset.card_biUnion]
    · apply Finset.card_le_card
      intro x hx
      obtain ⟨C, -, hx⟩ := Finset.mem_biUnion.1 hx
      exact (Finset.mem_inter.1 hx).2
    · intro C hC D hD hne
      exact Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left (hdisj C hC D hD hne))
  have hsmall : ∀ C ∈ 𝒞, 2 * (C ∩ X).card ≤ X.card := by
    intro C hC
    obtain ⟨c, hc, rfl⟩ := mem𝒞 C hC
    exact h c hc
  obtain ⟨A, hA𝒞, hA1, hA2⟩ := split_two 𝒞 (fun C => (C ∩ X).card) X.card hsum hsmall
  set B := 𝒞 \ A with hB
  refine ⟨W ∪ A.biUnion id, W ∪ B.biUnion id, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, id, Finset.mem_univ, iff_true]
    by_cases hx : x ∈ W
    · exact Or.inl (Or.inl hx)
    · have hC : comp G W x ∈ 𝒞 := Finset.mem_image.2 ⟨x, by simp [hx], rfl⟩
      by_cases hCA : comp G W x ∈ A
      · exact Or.inl (Or.inr ⟨_, hCA, self_mem_comp G hx⟩)
      · exact Or.inr (Or.inr ⟨_, Finset.mem_sdiff.2 ⟨hC, hCA⟩, self_mem_comp G hx⟩)
  · intro x hx y hy hxy
    have hx1 := (Finset.mem_sdiff.1 hx).1
    have hx2 := (Finset.mem_sdiff.1 hx).2
    have hy1 := (Finset.mem_sdiff.1 hy).1
    have hy2 := (Finset.mem_sdiff.1 hy).2
    have hyW : y ∉ W := fun h => hy2 (Finset.mem_union_left _ h)
    rcases Finset.mem_union.1 hx1 with hxW | hxA
    · exact hx2 (Finset.mem_union_left _ hxW)
    obtain ⟨C, hCA, hxC⟩ := Finset.mem_biUnion.1 hxA
    obtain ⟨c, -, rfl⟩ := mem𝒞 C (hA𝒞 hCA)
    exact hy2 (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, hCA, comp_closed G x hxC y hxy hyW⟩))
  · intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hx
    rcases Finset.mem_union.1 h1 with h | h1
    · exact h
    rcases Finset.mem_union.1 h2 with h | h2
    · exact h
    exfalso
    obtain ⟨C, hCA, hxC⟩ := Finset.mem_biUnion.1 h1
    obtain ⟨D, hDB, hxD⟩ := Finset.mem_biUnion.1 h2
    have hne : C ≠ D := fun e => (Finset.mem_sdiff.1 hDB).2 (e ▸ hCA)
    exact Finset.disjoint_left.1 (hdisj C (hA𝒞 hCA) D (Finset.mem_sdiff.1 hDB).1 hne) hxC hxD
  · have : ((W ∪ A.biUnion id) \ (W ∪ B.biUnion id)) ∩ X ⊆ A.biUnion (fun C => C ∩ X) := by
      intro x hx
      obtain ⟨h1, hX⟩ := Finset.mem_inter.1 hx
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 h1
      rcases Finset.mem_union.1 h1 with h | h
      · exact absurd (Finset.mem_union_left _ h) h2
      obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.1 h
      exact Finset.mem_biUnion.2 ⟨C, hC, Finset.mem_inter.2 ⟨hxC, hX⟩⟩
    have := (Finset.card_le_card this).trans Finset.card_biUnion_le
    omega
  · have : ((W ∪ B.biUnion id) \ (W ∪ A.biUnion id)) ∩ X ⊆ B.biUnion (fun C => C ∩ X) := by
      intro x hx
      obtain ⟨h1, hX⟩ := Finset.mem_inter.1 hx
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 h1
      rcases Finset.mem_union.1 h1 with h | h
      · exact absurd (Finset.mem_union_left _ h) h2
      obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.1 h
      exact Finset.mem_biUnion.2 ⟨C, hC, Finset.mem_inter.2 ⟨hxC, hX⟩⟩
    have := (Finset.card_le_card this).trans Finset.card_biUnion_le
    omega

end comp
end GM5_BS72

open GM5_BS72 in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (θ : ℕ) (hθe : Even θ) (hθ6 : 6 ≤ θ) (hG : NoGridMinor θ G) (X : Finset V) :
    ∃ V₁ V₂ : Finset V, IsSeparation G V₁ V₂ ∧ (V₁ ∩ V₂).card ≤ theta7 θ ∧
      (((V₁ \ V₂) ∩ X).card : ℚ) ≤ (1 - (theta8 θ : ℚ)⁻¹) * (X.card : ℚ) ∧
      (((V₂ \ V₁) ∩ X).card : ℚ) ≤ (1 - (theta8 θ : ℚ)⁻¹) * (X.card : ℚ) := by
  classical
  obtain ⟨h7, h8⟩ := GM5_BS72_k.theta7_ge θ hθ6
  have hq : ∀ a : ℕ, 3 * a ≤ 2 * X.card →
      (a : ℚ) ≤ (1 - (theta8 θ : ℚ)⁻¹) * (X.card : ℚ) := by
    intro a ha
    have h8q : (3 : ℚ) ≤ theta8 θ := by exact_mod_cast h8
    have hinv : (theta8 θ : ℚ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) h8q
    have haq : (3 : ℚ) * a ≤ 2 * X.card := by exact_mod_cast ha
    have hX : (0 : ℚ) ≤ X.card := by positivity
    nlinarith
  by_contra hno
  have hheavy : ∀ W : Finset V, W.card ≤ theta7 θ →
      ∃ x ∉ W, X.card < 2 * (comp G W x ∩ X).card := by
    intro W hW
    rcases heavy_or_sep G X W with h | ⟨V₁, V₂, hs, hW', h1, h2⟩
    · exact h
    · exact absurd ⟨V₁, V₂, hs, (Finset.card_le_card hW').trans hW, hq _ h1, hq _ h2⟩ hno
  let β : Finset V → Finset V := fun W =>
    if h : ∃ x ∉ W, X.card < 2 * (comp G W x ∩ X).card then comp G W h.choose else ∅
  have hβ : ∀ W : Finset V, W.card ≤ theta7 θ →
      ∃ x ∉ W, β W = comp G W x ∧ X.card < 2 * (comp G W x ∩ X).card := by
    intro W hW
    have h := hheavy W hW
    refine ⟨h.choose, h.choose_spec.1, ?_, h.choose_spec.2⟩
    simp only [β, dif_pos h]
  have hHaven : StableMSR.Recovery.Havens.Haven G (theta7 θ + 1) β := by
    constructor
    · intro W hW
      obtain ⟨x, hx, hβW, -⟩ := hβ W (by omega)
      rw [hβW]
      refine ⟨comp_cs G hx, ?_, ?_⟩
      · rw [Finset.disjoint_right]
        intro y hy
        exact not_mem_of_comp G hy
      · intro a ha b hab hb
        exact comp_closed G a ha b hab hb
    · intro W W' hW hW'
      obtain ⟨x, hx, hβW, hxX⟩ := hβ W (by omega)
      obtain ⟨x', hx', hβW', hxX'⟩ := hβ W' (by omega)
      left
      rw [hβW, hβW']
      have hlt : X.card < (comp G W x ∩ X).card + (comp G W' x' ∩ X).card := by omega
      obtain ⟨v, hv⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
        Finset.inter_subset_right Finset.inter_subset_right hlt
      rw [Finset.mem_inter] at hv
      exact ⟨v, (Finset.mem_inter.1 hv.1).1, (Finset.mem_inter.1 hv.2).1⟩
  have hK : Kbig θ ≤ theta7 θ + 1 := by
    have := GM5_BS72_k.upper θ hθ6
    omega
  exact hG (ExGrid.grid_minor_of_haven θ (by omega) G (theta7 θ + 1) β hHaven hK)
