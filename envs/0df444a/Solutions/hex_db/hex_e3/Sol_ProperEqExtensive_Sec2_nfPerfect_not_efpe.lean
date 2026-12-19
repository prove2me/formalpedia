-- Prove2me | solution 1 for ProperEqExtensive.Sec2.nfPerfect_not_efpe
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:38:42.592975+00:00
-- url     : https://prove2.me/submissions/3a15d089-edbc-4016-904b-2b379af9cb09

import Mathlib
import Definitions.hex_e5.hex_13.Def_ProperEqExtensive_EFPE
import Theorems.hex_d9.hex_2d.Thm_ProperEqExtensive_Sec21_expUtil_eq_U

noncomputable section

namespace ProperEqExtensive.NPE

open ProperEqExtensive

abbrev p1 : TFDP where
  m := 5
  k := 2
  root := 0
  parent := ![0, 1]
  dec := ![none, some 0, some 0, some 1, some 1]
  dec_eq_none_iff := by decide
  actions_nonempty := by decide
  depth := ![0, 1, 1, 2, 2]
  depth_lt := by decide


abbrev T : Fin 1 → TFDP := fun _ => p1

/-- One player: `A` then `a` (payoff 1) or `b` (payoff 0); or `B` (payoff 1). -/
abbrev game : EFG where
  n := 1
  T := T
  terms := [⟨![1], fun _ => (3 : Fin 5)⟩, ⟨![1], fun _ => (2 : Fin 5)⟩]

abbrev xstar : game.Profile := fun _ => ![1, 1, 0, 1, 0]

lemma uvec0 (x : game.Profile) : game.uvec 0 x = ![0, 0, 1, 1, 0] := by
  funext σ
  fin_cases σ <;> simp [EFG.uvec, List.filter]

section anc
variable (S : TFDP)
lemma anc_step {a b : Fin S.m} {j : Fin S.k} (h : S.dec b = some j) (hp : S.parent j = a) :
    S.Anc a b := Relation.ReflTransGen.single ⟨j, h, hp⟩

lemma anc_depth_le {a b : Fin S.m} (h : S.Anc a b) : S.depth a ≤ S.depth b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hr ih =>
    obtain ⟨j, hj, rfl⟩ := hr
    exact ih.trans (S.depth_lt _ j hj).le

lemma anc_cases {a b : Fin S.m} (h : S.Anc a b) (hne : a ≠ b) :
    ∃ j, S.dec b = some j ∧ S.Anc a (S.parent j) := by
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h with h1 | ⟨d, hd, j', hj', rfl⟩
  · exact absurd h1.symm hne
  · exact ⟨j', hj', hd⟩

lemma not_anc_depth {a b : Fin S.m} (h : S.depth b < S.depth a) : ¬ S.Anc a b :=
  fun h' => absurd (anc_depth_le S h') (not_le.2 h)

lemma not_anc_eq {a b : Fin S.m} (hne : a ≠ b) (h : S.depth a = S.depth b) : ¬ S.Anc a b := by
  intro h'
  obtain ⟨j, hj, h2⟩ := anc_cases S h' hne
  have := anc_depth_le S h2
  have := S.depth_lt b j hj
  omega

lemma not_anc_up {a b : Fin S.m} {j : Fin S.k} (hd : S.dec b = some j) (hne : a ≠ b)
    (h : ¬ S.Anc a (S.parent j)) : ¬ S.Anc a b := by
  intro h'
  obtain ⟨j', hj', h2⟩ := anc_cases S h' hne
  rw [hd] at hj'; cases hj'
  exact h h2
end anc

open Classical in
lemma sub1 (σ : Fin 5) : Finset.univ.filter (fun τ => p1.Anc σ τ) =
    (![Finset.univ, {1, 3, 4}, {2}, {3}, {4}] : Fin 5 → Finset (Fin 5)) σ := by
  fin_cases σ <;> ext τ <;> fin_cases τ <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      Fin.isValue, iff_true, iff_false, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] <;>
    first
    | (apply iff_of_true; (first | exact Relation.ReflTransGen.refl | exact anc_step _ rfl rfl | (refine Relation.ReflTransGen.tail ?_ ⟨_, rfl, rfl⟩; exact anc_step _ rfl rfl) | exact not_anc_depth _ (by decide) | exact not_anc_eq _ (by decide) (by decide) | exact not_anc_up _ rfl (by decide) (not_anc_eq _ (by decide) (by decide)) | exact not_anc_up _ rfl (by decide) (not_anc_depth _ (by decide))); decide)
    | (apply iff_of_false; (first | exact Relation.ReflTransGen.refl | exact anc_step _ rfl rfl | (refine Relation.ReflTransGen.tail ?_ ⟨_, rfl, rfl⟩; exact anc_step _ rfl rfl) | exact not_anc_depth _ (by decide) | exact not_anc_eq _ (by decide) (by decide) | exact not_anc_up _ rfl (by decide) (not_anc_eq _ (by decide) (by decide)) | exact not_anc_up _ rfl (by decide) (not_anc_depth _ (by decide))); decide)
    | (first | exact Relation.ReflTransGen.refl | exact anc_step _ rfl rfl | (refine Relation.ReflTransGen.tail ?_ ⟨_, rfl, rfl⟩; exact anc_step _ rfl rfl) | exact not_anc_depth _ (by decide) | exact not_anc_eq _ (by decide) (by decide) | exact not_anc_up _ rfl (by decide) (not_anc_eq _ (by decide) (by decide)) | exact not_anc_up _ rfl (by decide) (not_anc_depth _ (by decide)))


lemma acts1_0 : p1.acts 0 = {1, 2} := by decide
lemma acts1_1 : p1.acts 1 = {3, 4} := by decide

lemma W1 (u x : Fin 5 → ℝ) (σ : Fin 5) : p1.subVal u x σ =
    (∑ τ ∈ (![Finset.univ, {1, 3, 4}, {2}, {3}, {4}] : Fin 5 → Finset (Fin 5)) σ, u τ * x τ) / x σ := by
  unfold TFDP.subVal; rw [sub1]

lemma mem1 (x : Fin 5 → ℝ) (h0 : x 0 = 1) (e0 : x 0 = x 1 + x 2) (e1 : x 1 = x 3 + x 4)
    (hnn : ∀ σ, 0 ≤ x σ) : x ∈ p1.seqPoly := by
  refine ⟨h0, fun j => ?_, hnn⟩
  fin_cases j
  · show x 0 = ∑ σ ∈ p1.acts 0, x σ
    rw [acts1_0, Finset.sum_insert (by decide), Finset.sum_singleton]; exact e0
  · show x 1 = ∑ σ ∈ p1.acts 1, x σ
    rw [acts1_1, Finset.sum_insert (by decide), Finset.sum_singleton]; exact e1

section NF
open Classical NFGame

theorem U_update_eq_ip (Γ : EFG) (i : Fin Γ.n) (x : Γ.Profile) (y : Fin (Γ.T i).m → ℝ) :
    Γ.U i (Function.update x i y) = ip (Γ.uvec i x) y := by
  unfold EFG.U EFG.uvec ip
  have hp : ∀ t : EFGTerm Γ.n Γ.T, (∏ j, Function.update x i y j (t.seq j)) =
      y (t.seq i) * ∏ j ∈ Finset.univ.erase i, x j (t.seq j) := by
    intro t
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp_rw [hp]
  induction Γ.terms with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    rw [ih]
    have : ∀ σ : Fin (Γ.T i).m,
        (((if decide (t.seq i = σ) = true then t :: L.filter (fun t => decide (t.seq i = σ))
            else L.filter (fun t => decide (t.seq i = σ))).map
          (fun t => (t.pay i : ℝ) * ∏ j ∈ Finset.univ.erase i, x j (t.seq j))).sum) * y σ =
        (if t.seq i = σ then (t.pay i : ℝ) * (∏ j ∈ Finset.univ.erase i, x j (t.seq j)) * y σ else 0) +
          ((L.filter (fun t => decide (t.seq i = σ))).map
            (fun t => (t.pay i : ℝ) * ∏ j ∈ Finset.univ.erase i, x j (t.seq j))).sum * y σ := by
      intro σ
      by_cases h : t.seq i = σ <;> simp [h, add_mul]
    rw [Finset.sum_congr rfl (fun σ _ => this σ), Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    ring

theorem dev_eq_ip (Γ : EFG) (π : ∀ j, ↥(Γ.toVGame.V j) → ℝ) (i : Fin Γ.n) (a : ↥((Γ.T i).pure)) :
    Γ.toVGame.toNF.devUtil i a π =
      ip (Γ.uvec i (fun j => Γ.toVGame.expect π j)) (a : Fin (Γ.T i).m → ℝ) := by
  rw [← U_update_eq_ip]
  unfold NFGame.devUtil
  rw [Sec21.expUtil_eq_U]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    unfold VGame.expect
    simp only [Function.update_self, pureMixed]
    refine (Fintype.sum_eq_single a (fun b hb => ?_)).trans ?_
    · rw [ite_smul, if_neg (by exact hb), zero_smul]
    · rw [ite_smul, if_pos (by rfl), one_smul]
  · simp only [Function.update_of_ne hj]
    unfold VGame.expect
    simp [hj]

lemma pure_facts (S : TFDP) {s : Fin S.m → ℝ} (hs : s ∈ S.pure) :
    s ∈ S.seqPoly ∧ ∀ σ, s σ = 0 ∨ s σ = 1 := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hs
  refine ⟨(Finset.mem_filter.1 hb).2, fun σ => ?_⟩
  unfold TFDP.toReal
  split <;> simp

lemma vAa_mem : (![1, 1, 0, 1, 0] : Fin 5 → ℝ) ∈ p1.pure := by
  have e : p1.toReal ![true, true, false, true, false] = ![1, 1, 0, 1, 0] := by
    funext σ; fin_cases σ <;> simp [TFDP.toReal]
  refine Finset.mem_image.2 ⟨![true, true, false, true, false], Finset.mem_filter.2
    ⟨Finset.mem_univ _, ?_⟩, e⟩
  rw [e]
  exact mem1 _ (by simp) (by simp) (by simp) (fun σ => by fin_cases σ <;> simp)

lemma vB_mem : (![1, 0, 1, 0, 0] : Fin 5 → ℝ) ∈ p1.pure := by
  have e : p1.toReal ![true, false, true, false, false] = ![1, 0, 1, 0, 0] := by
    funext σ; fin_cases σ <;> simp [TFDP.toReal]
  refine Finset.mem_image.2 ⟨![true, false, true, false, false], Finset.mem_filter.2
    ⟨Finset.mem_univ _, ?_⟩, e⟩
  rw [e]
  exact mem1 _ (by simp) (by simp) (by simp) (fun σ => by fin_cases σ <;> simp)

lemma vAb_mem : (![1, 1, 0, 0, 1] : Fin 5 → ℝ) ∈ p1.pure := by
  have e : p1.toReal ![true, true, false, false, true] = ![1, 1, 0, 0, 1] := by
    funext σ; fin_cases σ <;> simp [TFDP.toReal]
  refine Finset.mem_image.2 ⟨![true, true, false, false, true], Finset.mem_filter.2
    ⟨Finset.mem_univ _, ?_⟩, e⟩
  rw [e]
  exact mem1 _ (by simp) (by simp) (by simp) (fun σ => by fin_cases σ <;> simp)

lemma flows (s : Fin 5 → ℝ) (hs : s ∈ p1.pure) : s 0 = 1 ∧ s 0 = s 1 + s 2 ∧ s 1 = s 3 + s 4 ∧
    (∀ σ, s σ = 0 ∨ s σ = 1) := by
  have h := pure_facts p1 hs
  refine ⟨h.1.1, ?_, ?_, h.2⟩
  · have := h.1.2.1 0
    rw [acts1_0, Finset.sum_insert (by decide), Finset.sum_singleton] at this
    exact this
  · have := h.1.2.1 1
    rw [acts1_1, Finset.sum_insert (by decide), Finset.sum_singleton] at this
    exact this

lemma V0_eq : p1.pure = {![1, 0, 1, 0, 0], ![1, 1, 0, 1, 0], ![1, 1, 0, 0, 1]} := by
  ext s
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hs
    obtain ⟨h0, h01, h13, hb⟩ := flows s hs
    rcases hb 1 with h1 | h1 <;> rcases hb 2 with h2 | h2 <;> rcases hb 3 with h3 | h3 <;>
      rcases hb 4 with h4 | h4 <;> (try linarith) <;>
      first
      | (left; funext σ; fin_cases σ <;> simp [h0, h1, h2, h3, h4] <;> done)
      | (right; left; funext σ; fin_cases σ <;> simp [h0, h1, h2, h3, h4] <;> done)
      | (right; right; funext σ; fin_cases σ <;> simp [h0, h1, h2, h3, h4] <;> done)
  · rintro (rfl | rfl | rfl)
    · exact vB_mem
    · exact vAa_mem
    · exact vAb_mem

/-- the trembling weights -/
def wt (δ : ℝ) (v : Fin 5 → ℝ) : ℝ := if v = ![1, 1, 0, 1, 0] then 1 - 2 * δ else δ

lemma ne12 : (![1, 0, 1, 0, 0] : Fin 5 → ℝ) ≠ ![1, 1, 0, 1, 0] := by
  intro h; have := congrFun h 1; simp at this
lemma ne13 : (![1, 0, 1, 0, 0] : Fin 5 → ℝ) ≠ ![1, 1, 0, 0, 1] := by
  intro h; have := congrFun h 1; simp at this
lemma ne23 : (![1, 1, 0, 1, 0] : Fin 5 → ℝ) ≠ ![1, 1, 0, 0, 1] := by
  intro h; have := congrFun h 3; simp at this

lemma sumV (f : (Fin 5 → ℝ) → (Fin 5 → ℝ)) :
    ∑ s : ↥(game.toVGame.V 0), f (s : Fin 5 → ℝ) =
      f ![1, 0, 1, 0, 0] + f ![1, 1, 0, 1, 0] + f ![1, 1, 0, 0, 1] := by
  rw [Finset.sum_coe_sort (game.toVGame.V 0) f]
  show ∑ s ∈ p1.pure, f s = _
  rw [V0_eq, Finset.sum_insert (by simp [ne12, ne13]), Finset.sum_insert (by simp [ne23]),
    Finset.sum_singleton, add_assoc]

lemma sumR (f : (Fin 5 → ℝ) → ℝ) :
    ∑ s : ↥(game.toVGame.V 0), f (s : Fin 5 → ℝ) =
      f ![1, 0, 1, 0, 0] + f ![1, 1, 0, 1, 0] + f ![1, 1, 0, 0, 1] := by
  rw [Finset.sum_coe_sort (game.toVGame.V 0) f]
  show ∑ s ∈ p1.pure, f s = _
  rw [V0_eq, Finset.sum_insert (by simp [ne12, ne13]), Finset.sum_insert (by simp [ne23]),
    Finset.sum_singleton, add_assoc]

lemma dev0 (π : ∀ j, ↥(game.toVGame.V j) → ℝ) (a : ↥(game.toVGame.V 0)) :
    game.toVGame.toNF.devUtil 0 a π = (a : Fin 5 → ℝ) 2 + (a : Fin 5 → ℝ) 3 := by
  have h := dev_eq_ip game π 0 a
  rw [h, uvec0]
  simp [ip, Fin.sum_univ_five]

open Filter Topology in
lemma nf_perfect : ∃ π : ∀ i, ↥(game.toVGame.V i) → ℝ,
    game.toVGame.toNF.IsPerfectEq π ∧ ∀ i, xstar i = game.toVGame.expect π i := by
  set εt : ℕ → ℝ := fun t => 1 / ((t : ℝ) + 1) with hεt
  have hpos : ∀ t, 0 < εt t := fun t => by simp only [hεt]; positivity
  have hle : ∀ t, εt t ≤ 1 := by
    intro t; simp only [hεt]
    rw [div_le_one (by positivity)]; have := (Nat.cast_nonneg t : (0:ℝ) ≤ t); linarith
  have hlim : Tendsto εt atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun _ s => wt 0 s, ⟨fun t _ s => wt (εt t / 4) s, εt, hpos, hlim, ?_, fun t i => ?_⟩, ?_⟩
  · refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun s => ?_
    unfold wt
    by_cases h : (s : Fin 5 → ℝ) = ![1, 1, 0, 1, 0]
    · simp only [h, if_true]
      have := ((hlim.div_const 4).const_mul 2).const_sub 1
      simpa using this
    · simp only [h, if_false]
      simpa using hlim.div_const 4
  · have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have he := hpos t
    have he1 := hle t
    refine ⟨⟨fun s => ?_, ?_⟩, fun a a' hlt => ?_⟩
    · show 0 < wt (εt t / 4) s
      unfold wt; split_ifs <;> linarith
    · show ∑ s : ↥(game.toVGame.V 0), wt (εt t / 4) (s : Fin 5 → ℝ) = 1
      rw [sumR]; unfold wt; simp [ne12, ne23]; ring
    · show wt (εt t / 4) a ≤ εt t
      rw [dev0, dev0] at hlt
      have hA := flows _ a.2
      have hA' := flows _ a'.2
      unfold wt
      split_ifs with h
      · exfalso
        rw [h] at hlt
        simp at hlt
        rcases hA'.2.2.2 1 with h1 | h1 <;> rcases hA'.2.2.2 2 with h2 | h2 <;>
          rcases hA'.2.2.2 3 with h3 | h3 <;> rcases hA'.2.2.2 4 with h4 | h4 <;>
          linarith [hA'.1, hA'.2.1, hA'.2.2.1]
      · linarith
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    funext σ
    show (![1, 1, 0, 1, 0] : Fin 5 → ℝ) σ = (∑ s : ↥(game.toVGame.V 0), wt 0 (s : Fin 5 → ℝ) • (s : Fin 5 → ℝ)) σ
    rw [sumV (fun s => wt 0 s • s)]
    unfold wt
    simp [ne12, ne23]

open Filter Topology in
lemma not_efpe : ¬ game.IsExtPerfectEq xstar := by
  rintro ⟨xt, εt, hpos, hε, hx, hbr⟩
  have hb : ∀ t, xt t 0 1 ≤ εt t := by
    intro t
    obtain ⟨hmem, hfm, hcond⟩ := hbr t 0
    have hu : game.uvec 0 (xt t) = ![0, 0, 1, 1, 0] := uvec0 _
    rw [hu] at hcond
    have hx1 := hfm 1
    have hx4 := hfm 4
    have h01 : (xt t 0) 1 = (xt t 0) 3 + (xt t 0) 4 := by
      have := hmem.2.1 1
      rw [acts1_1, Finset.sum_insert (by decide), Finset.sum_singleton] at this
      exact this
    have wA : p1.subVal ![0, 0, 1, 1, 0] (xt t 0) 1 = (xt t 0) 3 / (xt t 0) 1 := by
      rw [W1]; simp [Finset.sum_insert]
    have wB : p1.subVal ![0, 0, 1, 1, 0] (xt t 0) 2 = 1 := by
      rw [W1]; simp; exact (hfm 2).ne'
    have hlt : p1.subVal ![0, 0, 1, 1, 0] (xt t 0) 1 < p1.subVal ![0, 0, 1, 1, 0] (xt t 0) 2 := by
      rw [wA, wB, div_lt_one hx1]; linarith
    have := hcond 0 1 (by rw [acts1_0]; simp) 2 (by rw [acts1_0]; simp) hlt
    have hr := hmem.1
    simp only at this
    change xt t 0 1 ≤ εt t * xt t 0 0 at this
    rw [show xt t 0 0 = 1 from hr, mul_one] at this
    exact this
  have h1 : Tendsto (fun t => xt t 0 1) atTop (𝓝 (xstar 0 1)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hx 0) 1
  have := le_of_tendsto_of_tendsto' h1 hε hb
  simp at this
  linarith

end NF

end ProperEqExtensive.NPE

open ProperEqExtensive in
theorem solution :
    ∃ (Γ : EFG) (x : Γ.Profile),
      (∃ π : ∀ i, ↥(Γ.toVGame.V i) → ℝ,
          Γ.toVGame.toNF.IsPerfectEq π ∧ ∀ i, x i = Γ.toVGame.expect π i) ∧
      ¬ Γ.IsExtPerfectEq x :=
  ⟨ProperEqExtensive.NPE.game, ProperEqExtensive.NPE.xstar, ProperEqExtensive.NPE.nf_perfect,
    ProperEqExtensive.NPE.not_efpe⟩
